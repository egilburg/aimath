module

public import BifixTransformations.Basics

@[expose] public section

set_option autoImplicit false

/-!
# The inverse move: choosing `w`, splitting, reassembly, and exact recovery

Formalizes Sections 3 and 4 of *Generating bifix codes in recurrent languages*:
* existence of a strictly enclosed codeword when `X ≠ A^d ∩ F`;
* choice of a longest internal codeword `w` and the no-inversion lemma;
* left and right assignment tests (eq. (4));
* splitting and reassembly on a bi-infinite word `α`;
* independence of context and exact identification `B = predecessorSet X d w`;
* `B` is finite, `F`-maximal bifix, of degree `d`, every word is a factor of an `X`-word,
  `w` is proper internal in `B`, and `M_w(B) = X`.
-/

namespace BifixTransformations

/-! ### Existence of a strictly enclosed codeword (§3) -/

lemma exists_internal_of_ne_uniformLayer {A : Type*} [Fintype A] {F X : Set (List A)}
    (hF : IsRecurrentFactorial F) (hlet : HasLetter F)
    (hfin : X.Finite) (hmax : IsMaximalBifixIn F X)
    {d : ℕ} (hdeg : HasDegree F X d) (hne : X ≠ uniformLayer F d) :
    (internalCodewords X).Nonempty := by
  obtain ⟨L, hLpos, hL⟩ := maxLen_pos_of_maximal_hasLetter hlet hfin hmax
  have hcov : HasCoverageAt F X L := hasCoverage_of_maximal hF hmax hL hLpos
  obtain ⟨α, hα⟩ := exists_biInfFor hF hlet
  have hXne : X.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    obtain ⟨a, ha⟩ := hlet
    have := hmax.2 [a] ha (by simp) (by rw [h]; exact ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩⟩)
    simp [h] at this
  let S := hfin.toFinset
  have hSne : S.Nonempty := by
    obtain ⟨x, hx⟩ := hXne
    exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  let m := (S.image List.length).min' (hSne.image _)
  obtain ⟨x₀, hx₀S, hx₀len⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image List.length) (hSne.image _))
  have hx₀ : x₀ ∈ X := hfin.mem_toFinset.mp hx₀S
  have hmin : ∀ y ∈ X, m ≤ y.length := fun y hy =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hy))
  have hmpos : 0 < m := by
    change 0 < (S.image List.length).min' (hSne.image _)
    rw [← hx₀len]; exact List.length_pos_iff.mpr (hmax.1.2.1.1 x₀ hx₀)
  have huF : x₀.take (m - 1) ∈ F :=
    hF.2.1 (hmax.1.1 hx₀) (List.take_prefix _ _).isInfix
  have hshort : ∀ y ∈ X, (x₀.take (m - 1)).length < y.length := by
    intro y hy
    have h1 := hmin y hy
    rw [List.length_take, hx₀len]
    omega
  have hfu : parseCount X (x₀.take (m - 1)) = m := by
    rw [parseCount_of_short_word hmax.1.2 hshort, List.length_take, hx₀len]
    omega
  have hmd : m ≤ d := by
    rw [← hfu]; exact hdeg.1 _ huF
  rcases eq_or_lt_of_le hmd with hmeq | hmlt
  · exfalso
    have hlayer_sub : uniformLayer F d ⊆ X := by
      intro v ⟨hvF, hvlen⟩
      have hf := hdeg.1 v hvF
      have hadd := parseCount_add_occCount hmax.1.2 v
      have hocc_pos : 0 < occCount X v := by omega
      obtain ⟨⟨i, j⟩, hij, hj, hmem⟩ := (Set.ncard_pos (occSpans_finite X v)).mp hocc_pos
      have h1 := hmin _ hmem
      rw [slice_length v hj] at h1
      have hi0 : i = 0 := by omega
      have hjd : j = d := by omega
      subst hi0; subst hjd
      rwa [← hvlen, slice_all] at hmem
    apply hne
    ext v
    constructor
    · intro hvX
      refine ⟨hmax.1.1 hvX, ?_⟩
      have hge : d ≤ v.length := by rw [← hmeq]; exact hmin v hvX
      have hvpreF : v.take d ∈ F := hF.2.1 (hmax.1.1 hvX) (List.take_prefix d v).isInfix
      have hvpreL : (v.take d).length = d := by rw [List.length_take, Nat.min_eq_left hge]
      have hvpreX : v.take d ∈ X := hlayer_sub ⟨hvpreF, hvpreL⟩
      have heq := hmax.1.2.1.2 _ hvpreX v hvX (List.take_prefix d v)
      rw [← heq, hvpreL]
    · exact fun hv => hlayer_sub hv
  · have hfx₀ : parseCount X x₀ = m := by
      rw [parseCount_of_min_codeword hmax.1.2 hx₀ (by rw [hx₀len]; exact hmin), hx₀len]
    obtain ⟨a, b, hab, hbv⟩ := exists_biSlice_of_mem hα (hmax.1.1 hx₀)
    have hpos : 0 < enclCount X α a b := by
      rw [enclCount_eq_sub_parseCount hmax.1.2 hα hL hcov hdeg hab, hbv, hfx₀]
      omega
    obtain ⟨⟨h, l⟩, hh, hl, hi⟩ := (Set.ncard_pos (enclosures_finite_of_le (α := α) hL hab)).mp hpos
    refine ⟨x₀, hx₀, biSlice α h l, hi.2, biSlice α h a, biSlice α b l, ?_, ?_, ?_⟩
    · intro hp; have h1 := congrArg List.length hp; rw [biSlice_length, List.length_nil] at h1; omega
    · intro hs; have h1 := congrArg List.length hs; rw [biSlice_length, List.length_nil] at h1; omega
    · rw [← hbv, biSlice_append α hh.le hab, biSlice_append α (le_trans hh.le hab) hl.le]

lemma exists_longestInternal {A : Type*} {X : Set (List A)}
    (hfin : X.Finite) (hne : (internalCodewords X).Nonempty) :
    ∃ w : List A, IsLongestInternal X w := by
  have hIfin : (internalCodewords X).Finite := hfin.subset (fun _ h => h.1)
  let S := hIfin.toFinset
  have hSne : S.Nonempty := by
    obtain ⟨w, hw⟩ := hne
    exact ⟨w, hIfin.mem_toFinset.mpr hw⟩
  obtain ⟨w, hwS, hwlen⟩ := Finset.mem_image.mp (Finset.max'_mem (S.image List.length) (hSne.image _))
  refine ⟨w, hIfin.mem_toFinset.mp hwS, fun u hu => ?_⟩
  rw [hwlen]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (hIfin.mem_toFinset.mpr hu))

lemma parseCount_internal_lt_degree {A : Type*} {F X : Set (List A)}
    (hXF : X ⊆ F) (hX : IsBifixCode X) {α : ℤ → A} (hα : IsBiInfFor F α)
    {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L) (hcov : HasCoverageAt F X L)
    {d : ℕ} (hdeg : HasDegree F X d) {w : List A} (hw : w ∈ internalCodewords X) :
    parseCount X w < d := by
  obtain ⟨_, x, hxX, p, s, hp, hs, hps⟩ := hw
  obtain ⟨h, l, hhl, hxl⟩ := exists_biSlice_of_mem hα (hXF hxX)
  have hpp : 0 < p.length := List.length_pos_iff.mpr hp
  have hsp : 0 < s.length := List.length_pos_iff.mpr hs
  have hlen : p.length + w.length + s.length = (l - h).toNat := by
    rw [← biSlice_length α, hxl, ← hps]; simp [List.length_append]; omega
  let i : ℤ := h + p.length
  let j : ℤ := i + w.length
  have hwi : biSlice α i j = w := by
    have : slice (biSlice α h l) p.length (p.length + w.length) = w := by
      rw [hxl, ← hps]; exact slice_of_append p w s
    rw [biSlice_slice α (by omega : h + ((p.length + w.length : ℕ) : ℤ) ≤ l)] at this
    simpa [i, j, add_assoc] using this
  have he : isInterval X α h l := ⟨by omega, by rwa [hxl]⟩
  have hij_le : i ≤ j := by omega
  have hpos : 0 < enclCount X α i j :=
    (Set.ncard_pos (enclosures_finite_of_le (α := α) hL hij_le)).mpr
      ⟨(h, l), by omega, by omega, he⟩
  have heq := enclCount_add_parseCount_eq_degree hX hα hL hcov hdeg hij_le
  rw [hwi] at heq
  omega

/-! ### No-inversion lemma and assignment tests (eq. (4)) -/

lemma no_inversion_of_longestInternal {A : Type*} {X : Set (List A)}
    (hX : IsBifixCode X) {w : List A} (hw : IsLongestInternal X w)
    {α : ℤ → A} {i j h₁ l₁ h₂ l₂ : ℤ}
    (hij : isInterval X α i j) (hwi : biSlice α i j = w)
    (he₁ : isInterval X α h₁ l₁) (_hh₁ : h₁ < i) (_hl₁ : j < l₁)
    (he₂ : isInterval X α h₂ l₂) (hh₂ : h₂ < i) (hl₂ : j < l₂)
    (hord : h₁ < h₂) : l₁ < l₂ := by
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with heq | hlt
  · subst heq
    have := isInterval_unique_start hX.2 he₁ he₂
    omega
  · have hmem : biSlice α h₂ l₂ ∈ internalCodewords X := by
      refine ⟨he₂.2, biSlice α h₁ l₁, he₁.2, biSlice α h₁ h₂, biSlice α l₂ l₁, ?_, ?_, ?_⟩
      · intro hp; have h1 := congrArg List.length hp; rw [biSlice_length, List.length_nil] at h1; have := hij.1; omega
      · intro hs; have h1 := congrArg List.length hs; rw [biSlice_length, List.length_nil] at h1; have := hij.1; omega
      · rw [biSlice_append α hord.le he₂.1.le, biSlice_append α (le_trans hord.le he₂.1.le) hlt.le]
    have hle := hw.2 _ hmem
    rw [← hwi, biSlice_length, biSlice_length] at hle
    have := hij.1
    omega

lemma isAssignedCopy_iff_earliest {A : Type*} {X : Set (List A)}
    (_hX : IsBifixCode X) {α : ℤ → A} {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L)
    {h l i j : ℤ} (_he : isInterval X α h l) :
    isAssignedCopy X α h l i j ↔
      h < i ∧ j < l ∧ isInterval X α i j ∧
      ∀ h' l' : ℤ, isInterval X α h' l' → h' < i → j < l' → h ≤ h' := by
  constructor
  · rintro ⟨hhi, hjl, hij, hzero⟩
    refine ⟨hhi, hjl, hij, fun h' l' hi' h'i jl' => ?_⟩
    by_contra hlt
    push Not at hlt
    have hfin : (enclosures X α h j).Finite :=
      enclosures_finite_of_le (α := α) hL (by have := hij.1; omega)
    have hpos : 0 < (enclosures X α h j).ncard :=
      (Set.ncard_pos hfin).mpr ⟨(h', l'), hlt, jl', hi'⟩
    rw [enclCount] at hzero
    omega
  · rintro ⟨hhi, hjl, hij, hmin⟩
    refine ⟨hhi, hjl, hij, ?_⟩
    have hemp : enclosures X α h j = ∅ := by
      ext ⟨h', l'⟩
      simp only [enclosures, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h'h, jl', hi'⟩
      have := hmin h' l' hi' (by omega) jl'
      omega
    rw [enclCount, hemp, Set.ncard_empty]

lemma isAssignedCopy_iff_parseCount_prefix {A : Type*} {F X : Set (List A)}
    (hX : IsBifixCode X) {α : ℤ → A} (hα : IsBiInfFor F α)
    {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L) (hcov : HasCoverageAt F X L)
    {d : ℕ} (hdeg : HasDegree F X d)
    {h l i j : ℤ} :
    isAssignedCopy X α h l i j ↔
      h < i ∧ j < l ∧ isInterval X α i j ∧ parseCount X (biSlice α h j) = d := by
  constructor
  · rintro ⟨hhi, hjl, hij, hzero⟩
    refine ⟨hhi, hjl, hij, ?_⟩
    have := enclCount_add_parseCount_eq_degree hX hα hL hcov hdeg
      (by have := hij.1; omega : h ≤ j)
    omega
  · rintro ⟨hhi, hjl, hij, hpc⟩
    refine ⟨hhi, hjl, hij, ?_⟩
    have := enclCount_add_parseCount_eq_degree hX hα hL hcov hdeg
      (by have := hij.1; omega : h ≤ j)
    omega

lemma isAssignedCopy_iff_enclCount_suffix {A : Type*} {X : Set (List A)}
    (hX : IsBifixCode X) {w : List A} (hw : IsLongestInternal X w)
    {α : ℤ → A} {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L)
    {h l i j : ℤ} (he : isInterval X α h l)
    (hhi : h < i) (hjl : j < l) (hij : isInterval X α i j) (hwi : biSlice α i j = w) :
    isAssignedCopy X α h l i j ↔ enclCount X α i l = enclCount X α i j - 1 := by
  have hsub : enclosures X α i l ⊆ enclosures X α i j \ {(h, l)} := by
    rintro ⟨h', l'⟩ ⟨h'i, ll', hi'⟩
    refine ⟨⟨h'i, by omega, hi'⟩, ?_⟩
    simp only [Set.mem_singleton_iff, Prod.mk.injEq]
    rintro ⟨_, rfl⟩
    omega
  have hfin_ij : (enclosures X α i j).Finite := enclosures_finite_of_le (α := α) hL hij.1.le
  have hmem_hl : (h, l) ∈ enclosures X α i j := ⟨hhi, hjl, he⟩
  have hcard_diff : (enclosures X α i j \ {(h, l)}).ncard = enclCount X α i j - 1 := by
    rw [enclCount, Set.ncard_sdiff_singleton_of_mem hmem_hl]
  have hfin_diff : (enclosures X α i j \ {(h, l)}).Finite := hfin_ij.subset Set.sdiff_subset
  rw [isAssignedCopy_iff_earliest hX hL he]
  constructor
  · rintro ⟨_, _, _, hmin⟩
    have heq : enclosures X α i l = enclosures X α i j \ {(h, l)} := by
      apply Set.Subset.antisymm hsub
      rintro ⟨h', l'⟩ ⟨⟨h'i, jl', hi'⟩, hne⟩
      refine ⟨h'i, ?_, hi'⟩
      have hle : h ≤ h' := hmin h' l' hi' h'i jl'
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exfalso
        exact hne (Prod.ext rfl (isInterval_unique_end hX.1 hi' he))
      · exact no_inversion_of_longestInternal hX hw hij hwi he hhi hjl hi' h'i jl' hlt
    rw [enclCount, heq, hcard_diff]
  · intro hcard
    refine ⟨hhi, hjl, hij, fun h' l' hi' h'i jl' => ?_⟩
    have heq : enclosures X α i l = enclosures X α i j \ {(h, l)} :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [hcard_diff, ← enclCount, hcard]) hfin_diff
    by_contra hlt
    push Not at hlt
    have hne : (h', l') ≠ (h, l) := by intro heq'; have := congrArg Prod.fst heq'; omega
    have hmem : (h', l') ∈ enclosures X α i l := by
      rw [heq]; exact ⟨⟨h'i, jl', hi'⟩, hne⟩
    have hll' : l < l' := hmem.2.1
    have hlinv := no_inversion_of_longestInternal hX hw hij hwi hi' h'i jl' he hhi hjl hlt
    omega

lemma isAssignedCopy_iff_parseCount_suffix {A : Type*} {F X : Set (List A)}
    (hX : IsBifixCode X) {w : List A} (hw : IsLongestInternal X w)
    {α : ℤ → A} (hα : IsBiInfFor F α)
    {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L) (hcov : HasCoverageAt F X L)
    {d : ℕ} (hdeg : HasDegree F X d)
    {h l i j : ℤ} (he : isInterval X α h l)
    (hhi : h < i) (hjl : j < l) (hij : isInterval X α i j) (hwi : biSlice α i j = w) :
    isAssignedCopy X α h l i j ↔ parseCount X (biSlice α i l) = parseCount X w + 1 := by
  have h1 := enclCount_add_parseCount_eq_degree hX hα hL hcov hdeg hij.1.le
  have h2 := enclCount_add_parseCount_eq_degree hX hα hL hcov hdeg
    (by have := hij.1; omega : i ≤ l)
  have hmem : (h, l) ∈ enclosures X α i j := ⟨hhi, hjl, he⟩
  have hpos : 0 < enclCount X α i j :=
    (Set.ncard_pos (enclosures_finite_of_le (α := α) hL hij.1.le)).mpr ⟨(h, l), hmem⟩
  rw [hwi] at h1
  rw [isAssignedCopy_iff_enclCount_suffix hX hw hL he hhi hjl hij hwi]
  omega

lemma exists_unique_assigned_enclosure {A : Type*} {X : Set (List A)}
    (hX : IsBifixCode X) {α : ℤ → A} {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L)
    {i j : ℤ} (hij : isInterval X α i j)
    (hpos : 0 < enclCount X α i j) :
    ∃! p : ℤ × ℤ, isInterval X α p.1 p.2 ∧ isAssignedCopy X α p.1 p.2 i j := by
  have hfin : (enclosures X α i j).Finite := enclosures_finite_of_le (α := α) hL hij.1.le
  let S := hfin.toFinset
  have hSne : S.Nonempty := by
    obtain ⟨p, hp⟩ := (Set.ncard_pos hfin).mp hpos
    exact ⟨p, hfin.mem_toFinset.mpr hp⟩
  let h₀ := (S.image Prod.fst).min' (hSne.image _)
  obtain ⟨⟨h, l⟩, hmemS, hfst⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image Prod.fst) (hSne.image _))
  dsimp only at hfst
  have hmem : (h, l) ∈ enclosures X α i j := hfin.mem_toFinset.mp hmemS
  have hmin : ∀ h' l' : ℤ, isInterval X α h' l' → h' < i → j < l' → h ≤ h' := by
    intro h' l' hi' h'i jl'
    rw [hfst]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst (hfin.mem_toFinset.mpr (show (h', l') ∈ _ from ⟨h'i, jl', hi'⟩)))
  refine ⟨(h, l), ⟨hmem.2.2, (isAssignedCopy_iff_earliest hX hL hmem.2.2).mpr
    ⟨hmem.1, hmem.2.1, hij, hmin⟩⟩, ?_⟩
  rintro ⟨h', l'⟩ ⟨hi', hass⟩
  have hmin' := ((isAssignedCopy_iff_earliest hX hL hi').mp hass).2.2.2
  have h1 : h ≤ h' := hmin h' l' hi' hass.1 hass.2.1
  have h2 : h' ≤ h := hmin' h l hmem.2.2 hmem.1 hmem.2.1
  have hh : h' = h := le_antisymm h2 h1
  subst hh
  exact Prod.ext rfl (isInterval_unique_end hX.1 hi' hmem.2.2)

/-! ### Splitting and reassembly on `α` (§4) -/

/-- The new intervals produced by removing `w` and splitting each enclosing interval of `X`
at its assigned copies of `w`. -/
def isNewInterval {A : Type*} (X : Set (List A)) (w : List A) (α : ℤ → A)
    (a b : ℤ) : Prop :=
  (isInterval X α a b ∧ biSlice α a b ≠ w ∧
    ¬ ∃ i j : ℤ, biSlice α i j = w ∧ isAssignedCopy X α a b i j) ∨
  (∃ l i j : ℤ, isInterval X α a l ∧ biSlice α i j = w ∧ isAssignedCopy X α a l i j ∧
    b = j ∧ ∀ i' j' : ℤ, biSlice α i' j' = w → isAssignedCopy X α a l i' j' → i ≤ i') ∨
  (∃ h₀ i j : ℤ, isInterval X α h₀ b ∧ biSlice α i j = w ∧ isAssignedCopy X α h₀ b i j ∧
    a = i ∧ ∀ i' j' : ℤ, biSlice α i' j' = w → isAssignedCopy X α h₀ b i' j' → i' ≤ i) ∨
  (∃ h₀ l₀ i₁ j₁ i₂ j₂ : ℤ, isInterval X α h₀ l₀ ∧
    biSlice α i₁ j₁ = w ∧ isAssignedCopy X α h₀ l₀ i₁ j₁ ∧
    biSlice α i₂ j₂ = w ∧ isAssignedCopy X α h₀ l₀ i₂ j₂ ∧
    i₁ < i₂ ∧ a = i₁ ∧ b = j₂ ∧
    ∀ i' j' : ℤ, biSlice α i' j' = w → isAssignedCopy X α h₀ l₀ i' j' → i₁ < i' → i₂ ≤ i')

lemma assigned_copies_finite {A : Type*} {X : Set (List A)} {w : List A} {α : ℤ → A}
    (h l : ℤ) :
    {p : ℤ × ℤ | biSlice α p.1 p.2 = w ∧ isAssignedCopy X α h l p.1 p.2}.Finite := by
  have hsub : {p : ℤ × ℤ | biSlice α p.1 p.2 = w ∧ isAssignedCopy X α h l p.1 p.2} ⊆
      ((Finset.Icc h l ×ˢ Finset.Icc h l : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    rintro ⟨i, j⟩ ⟨_, hhi, hjl, hij, _⟩
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    have := hij.1
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  exact (Finset.finite_toSet _).subset hsub

lemma assigned_end_eq_add {A : Type*} {w : List A} {α : ℤ → A}
    {i j : ℤ} (hij : i ≤ j) (hwi : biSlice α i j = w) : j = i + w.length := by
  have := congrArg List.length hwi
  rw [biSlice_length] at this
  omega

lemma assigned_start_eq_sub {A : Type*} {w : List A} {α : ℤ → A}
    {i j : ℤ} (hij : i ≤ j) (hwi : biSlice α i j = w) : i = j - w.length := by
  have := congrArg List.length hwi
  rw [biSlice_length] at this
  omega

lemma isNewInterval_lt {A : Type*} {X : Set (List A)} {w : List A} {α : ℤ → A}
    {a b : ℤ} (hn : isNewInterval X w α a b) : a < b := by
  rcases hn with ⟨hi, _, _⟩ | ⟨_, i, j, _, _, hass, rfl, _⟩ |
      ⟨_, i, j, _, _, hass, rfl, _⟩ | ⟨_, _, i₁, j₁, i₂, j₂, _, _, _, _, ha2, hlt, rfl, rfl, _⟩
  · exact hi.1
  · have := hass.1; have := hass.2.2.1.1; omega
  · have := hass.2.1; have := hass.2.2.1.1; omega
  · have := ha2.2.2.1.1; omega

lemma isNewInterval_exists_start {A : Type*} {F X : Set (List A)}
    (hXF : X ⊆ F) (hX : IsBifixCode X) {w : List A} (hw : IsLongestInternal X w)
    {α : ℤ → A} (hα : IsBiInfFor F α)
    {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L) (hcov : HasCoverageAt F X L)
    {d : ℕ} (hdeg : HasDegree F X d) (a : ℤ) :
    ∃ b : ℤ, isNewInterval X w α a b := by
  obtain ⟨l, hl, _⟩ := unique_interval_start_of_coverage hX hα hL hcov a
  by_cases haw : biSlice α a l = w
  · have hpos : 0 < enclCount X α a l := by
      have h1 := enclCount_add_parseCount_eq_degree hX hα hL hcov hdeg hl.1.le
      have h2 := parseCount_internal_lt_degree hXF hX hα hL hcov hdeg hw.1
      rw [haw] at h1
      omega
    obtain ⟨⟨h₀, l₀⟩, ⟨he₀, hass₀⟩, _⟩ := exists_unique_assigned_enclosure hX hL hl hpos
    let nexts := {p : ℤ × ℤ | biSlice α p.1 p.2 = w ∧ isAssignedCopy X α h₀ l₀ p.1 p.2 ∧ a < p.1}
    have hfin : nexts.Finite := (assigned_copies_finite h₀ l₀).subset (fun _ h => ⟨h.1, h.2.1⟩)
    by_cases hne : nexts.Nonempty
    · let S := hfin.toFinset
      have hSne : S.Nonempty := hfin.toFinset_nonempty.mpr hne
      obtain ⟨⟨i₂, j₂⟩, hmS, hfst⟩ :=
        Finset.mem_image.mp (Finset.min'_mem (S.image Prod.fst) (hSne.image _))
      have hm := hfin.mem_toFinset.mp hmS
      refine ⟨j₂, Or.inr (Or.inr (Or.inr ⟨h₀, l₀, a, l, i₂, j₂, he₀, haw, hass₀,
        hm.1, hm.2.1, hm.2.2, rfl, rfl, ?_⟩))⟩
      intro i' j' hw' hass' hlt'
      dsimp only at hfst
      rw [hfst]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst (hfin.mem_toFinset.mpr (show (i', j') ∈ _ from ⟨hw', hass', hlt'⟩)))
    · refine ⟨l₀, Or.inr (Or.inr (Or.inl ⟨h₀, a, l, he₀, haw, hass₀, rfl, ?_⟩))⟩
      intro i' j' hw' hass'
      by_contra hgt
      push Not at hgt
      exact hne ⟨(i', j'), hw', hass', hgt⟩
  · let copies := {p : ℤ × ℤ | biSlice α p.1 p.2 = w ∧ isAssignedCopy X α a l p.1 p.2}
    have hfin : copies.Finite := assigned_copies_finite a l
    by_cases hne : copies.Nonempty
    · let S := hfin.toFinset
      have hSne : S.Nonempty := hfin.toFinset_nonempty.mpr hne
      obtain ⟨⟨i₁, j₁⟩, hmS, hfst⟩ :=
        Finset.mem_image.mp (Finset.min'_mem (S.image Prod.fst) (hSne.image _))
      have hm := hfin.mem_toFinset.mp hmS
      refine ⟨j₁, Or.inr (Or.inl ⟨l, i₁, j₁, hl, hm.1, hm.2, rfl, ?_⟩)⟩
      intro i' j' hw' hass'
      dsimp only at hfst
      rw [hfst]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst (hfin.mem_toFinset.mpr (show (i', j') ∈ _ from ⟨hw', hass'⟩)))
    · refine ⟨l, Or.inl ⟨hl, haw, ?_⟩⟩
      rintro ⟨i, j, hw', hass'⟩
      exact hne ⟨(i, j), hw', hass'⟩

lemma isNewInterval_unique_start {A : Type*} {X : Set (List A)}
    (hX : IsBifixCode X) {w : List A} {α : ℤ → A} {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L)
    {a b₁ b₂ : ℤ}
    (h1 : isNewInterval X w α a b₁) (h2 : isNewInterval X w α a b₂) : b₁ = b₂ := by
  have not_w_of_assigned : ∀ {h l i j : ℤ}, isInterval X α h l →
      isAssignedCopy X α h l i j → biSlice α h l ≠ w → True := fun _ _ _ => trivial
  have hcopy_disj : ∀ {h l i j : ℤ}, isInterval X α h l →
      isAssignedCopy X α h l i j → biSlice α i j = w → biSlice α h l ≠ w := by
    intro h l i j he hass hwi heq
    have h1' := congrArg List.length hwi
    have h2' := congrArg List.length heq
    rw [biSlice_length] at h1' h2'
    have := hass.1; have := hass.2.1; have := hass.2.2.1.1
    omega
  have has_uniq_encl : ∀ {h₁ l₁ h₂ l₂ i j₁ j₂ : ℤ},
      isInterval X α h₁ l₁ → isAssignedCopy X α h₁ l₁ i j₁ →
      isInterval X α h₂ l₂ → isAssignedCopy X α h₂ l₂ i j₂ →
      h₁ = h₂ ∧ l₁ = l₂ ∧ j₁ = j₂ := by
    intro h₁ l₁ h₂ l₂ i j₁ j₂ he₁ ha₁ he₂ ha₂
    have hj : j₁ = j₂ := isInterval_unique_end hX.1 ha₁.2.2.1 ha₂.2.2.1
    subst hj
    have hm1 := ((isAssignedCopy_iff_earliest hX hL he₁).mp ha₁).2.2.2
    have hm2 := ((isAssignedCopy_iff_earliest hX hL he₂).mp ha₂).2.2.2
    have hh : h₁ = h₂ := le_antisymm (hm1 h₂ l₂ he₂ ha₂.1 ha₂.2.1) (hm2 h₁ l₁ he₁ ha₁.1 ha₁.2.1)
    subst hh
    exact ⟨rfl, isInterval_unique_end hX.1 he₁ he₂, rfl⟩
  -- Compare cases: (retained | first) start at non-`w` interval `a`; (last | middle) start at `w`-interval `a`!
  rcases h1 with ⟨hi₁, hne₁, hno₁⟩ | ⟨l₁, i₁, j₁, hi₁, hw₁, ha₁, hb₁, hm₁⟩ |
      ⟨h₀₁, i₁, j₁, he₁, hw₁, ha₁, ha₁e, hm₁⟩ |
      ⟨h₀₁, l₀₁, i₁, j₁, i₂, j₂, he₁, hw₁, ha₁, hw₂, ha₂, hlt₁, ha₁e, hb₁, hm₁⟩ <;>
  rcases h2 with ⟨hi₂, hne₂, hno₂⟩ | ⟨l₂, i₁', j₁', hi₂, hw₁', ha₁', hb₂, hm₂⟩ |
      ⟨h₀₂, i₁', j₁', he₂, hw₁', ha₁', ha₂e, hm₂⟩ |
      ⟨h₀₂, l₀₂, i₁', j₁', i₂', j₂', he₂, hw₁', ha₁', hw₂', ha₂', hlt₂, ha₂e, hb₂, hm₂⟩
  · exact isInterval_unique_end hX.1 hi₁ hi₂
  · have hl := isInterval_unique_end hX.1 hi₁ hi₂; subst hl
    exact absurd ⟨i₁', j₁', hw₁', ha₁'⟩ hno₁
  · subst a; exact absurd (isInterval_unique_end hX.1 hi₁ ha₁'.2.2.1 ▸ hw₁') hne₁
  · subst a; exact absurd (isInterval_unique_end hX.1 hi₁ ha₁'.2.2.1 ▸ hw₁') hne₁
  · have hl := isInterval_unique_end hX.1 hi₁ hi₂; rw [← hl] at hno₂
    exact absurd ⟨i₁, j₁, hw₁, ha₁⟩ hno₂
  · have hl := isInterval_unique_end hX.1 hi₁ hi₂; subst l₂
    have hi_eq : i₁ = i₁' := le_antisymm (hm₁ i₁' j₁' hw₁' ha₁') (hm₂ i₁ j₁ hw₁ ha₁)
    rw [hb₁, hb₂]; subst hi_eq
    exact isInterval_unique_end hX.1 ha₁.2.2.1 ha₁'.2.2.1
  · subst a; exact absurd (isInterval_unique_end hX.1 hi₁ ha₁'.2.2.1 ▸ hw₁')
      (hcopy_disj hi₁ ha₁ hw₁)
  · subst a; exact absurd (isInterval_unique_end hX.1 hi₁ ha₁'.2.2.1 ▸ hw₁')
      (hcopy_disj hi₁ ha₁ hw₁)
  · subst a; exact absurd (isInterval_unique_end hX.1 hi₂ ha₁.2.2.1 ▸ hw₁) hne₂
  · subst a; exact absurd (isInterval_unique_end hX.1 hi₂ ha₁.2.2.1 ▸ hw₁)
      (hcopy_disj hi₂ ha₁' hw₁')
  · rw [ha₂e] at ha₁e
    have hi_eq : i₁ = i₁' := ha₁e.symm
    subst hi_eq
    exact (has_uniq_encl he₁ ha₁ he₂ ha₁').2.1
  · rw [ha₂e] at ha₁e
    have hi_eq : i₁ = i₁' := ha₁e.symm
    subst hi_eq
    obtain ⟨hh, hl, _⟩ := has_uniq_encl he₁ ha₁ he₂ ha₁'
    subst hh; subst hl
    have := hm₁ i₂' j₂' hw₂' ha₂'
    omega
  · subst a; exact absurd (isInterval_unique_end hX.1 hi₂ ha₁.2.2.1 ▸ hw₁) hne₂
  · subst a; exact absurd (isInterval_unique_end hX.1 hi₂ ha₁.2.2.1 ▸ hw₁)
      (hcopy_disj hi₂ ha₁' hw₁')
  · rw [ha₂e] at ha₁e
    have hi_eq : i₁ = i₁' := ha₁e.symm
    subst hi_eq
    obtain ⟨hh, hl, _⟩ := has_uniq_encl he₁ ha₁ he₂ ha₁'
    subst hh; subst hl
    have := hm₂ i₂ j₂ hw₂ ha₂
    omega
  · rw [ha₂e] at ha₁e
    have hi_eq : i₁ = i₁' := ha₁e.symm
    subst hi_eq
    obtain ⟨hh, hl, _⟩ := has_uniq_encl he₁ ha₁ he₂ ha₁'
    subst hh; subst hl
    have hi2_eq : i₂ = i₂' :=
      le_antisymm (hm₁ i₂' j₂' hw₂' ha₂' hlt₂) (hm₂ i₂ j₂ hw₂ ha₂ hlt₁)
    rw [hb₁, hb₂]; subst hi2_eq
    exact isInterval_unique_end hX.1 ha₂.2.2.1 ha₂'.2.2.1

lemma isNewInterval_exists_end {A : Type*} {F X : Set (List A)}
    (hXF : X ⊆ F) (hX : IsBifixCode X) {w : List A} (hw : IsLongestInternal X w)
    {α : ℤ → A} (hα : IsBiInfFor F α)
    {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L) (hcov : HasCoverageAt F X L)
    {d : ℕ} (hdeg : HasDegree F X d) (b : ℤ) :
    ∃ a : ℤ, isNewInterval X w α a b := by
  obtain ⟨h, hh, _⟩ := unique_interval_end_of_coverage hX hα hL hcov b
  by_cases hbw : biSlice α h b = w
  · have hpos : 0 < enclCount X α h b := by
      have h1 := enclCount_add_parseCount_eq_degree hX hα hL hcov hdeg hh.1.le
      have h2 := parseCount_internal_lt_degree hXF hX hα hL hcov hdeg hw.1
      rw [hbw] at h1
      omega
    obtain ⟨⟨h₀, l₀⟩, ⟨he₀, hass₀⟩, _⟩ := exists_unique_assigned_enclosure hX hL hh hpos
    let prevs := {p : ℤ × ℤ | biSlice α p.1 p.2 = w ∧ isAssignedCopy X α h₀ l₀ p.1 p.2 ∧ p.1 < h}
    have hfin : prevs.Finite := (assigned_copies_finite h₀ l₀).subset (fun _ h' => ⟨h'.1, h'.2.1⟩)
    by_cases hne : prevs.Nonempty
    · let S := hfin.toFinset
      have hSne : S.Nonempty := hfin.toFinset_nonempty.mpr hne
      obtain ⟨⟨i₁, j₁⟩, hmS, hfst⟩ :=
        Finset.mem_image.mp (Finset.max'_mem (S.image Prod.fst) (hSne.image _))
      have hm := hfin.mem_toFinset.mp hmS
      refine ⟨i₁, Or.inr (Or.inr (Or.inr ⟨h₀, l₀, i₁, j₁, h, b, he₀, hm.1, hm.2.1,
        hbw, hass₀, hm.2.2, rfl, rfl, ?_⟩))⟩
      intro i' j' hw' hass' hlt'
      by_contra hlt_h
      push Not at hlt_h
      have hle : i' ≤ i₁ := by
        dsimp only at hfst
        rw [hfst]
        exact Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.fst
          (hfin.mem_toFinset.mpr (show (i', j') ∈ _ from ⟨hw', hass', hlt_h⟩)))
      omega
    · refine ⟨h₀, Or.inr (Or.inl ⟨l₀, h, b, he₀, hbw, hass₀, rfl, ?_⟩)⟩
      intro i' j' hw' hass'
      by_contra hlt
      push Not at hlt
      exact hne ⟨(i', j'), hw', hass', hlt⟩
  · let copies := {p : ℤ × ℤ | biSlice α p.1 p.2 = w ∧ isAssignedCopy X α h b p.1 p.2}
    have hfin : copies.Finite := assigned_copies_finite h b
    by_cases hne : copies.Nonempty
    · let S := hfin.toFinset
      have hSne : S.Nonempty := hfin.toFinset_nonempty.mpr hne
      obtain ⟨⟨i_t, j_t⟩, hmS, hfst⟩ :=
        Finset.mem_image.mp (Finset.max'_mem (S.image Prod.fst) (hSne.image _))
      have hm := hfin.mem_toFinset.mp hmS
      refine ⟨i_t, Or.inr (Or.inr (Or.inl ⟨h, i_t, j_t, hh, hm.1, hm.2, rfl, ?_⟩))⟩
      intro i' j' hw' hass'
      dsimp only at hfst
      rw [hfst]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.fst (hfin.mem_toFinset.mpr (show (i', j') ∈ _ from ⟨hw', hass'⟩)))
    · refine ⟨h, Or.inl ⟨hh, hbw, ?_⟩⟩
      rintro ⟨i, j, hw', hass'⟩
      exact hne ⟨(i, j), hw', hass'⟩

lemma isNewInterval_unique_end {A : Type*} {X : Set (List A)}
    (hX : IsBifixCode X) {w : List A} {α : ℤ → A} {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L)
    {a₁ a₂ b : ℤ}
    (h1 : isNewInterval X w α a₁ b) (h2 : isNewInterval X w α a₂ b) : a₁ = a₂ := by
  have hcopy_disj : ∀ {h l i j : ℤ}, isInterval X α h l →
      isAssignedCopy X α h l i j → biSlice α i j = w → biSlice α h l ≠ w := by
    intro h l i j he hass hwi heq
    have h1' := congrArg List.length hwi
    have h2' := congrArg List.length heq
    rw [biSlice_length] at h1' h2'
    have := hass.1; have := hass.2.1; have := hass.2.2.1.1
    omega
  have has_uniq_encl : ∀ {h₁ l₁ h₂ l₂ i₁ i₂ j : ℤ},
      isInterval X α h₁ l₁ → isAssignedCopy X α h₁ l₁ i₁ j →
      isInterval X α h₂ l₂ → isAssignedCopy X α h₂ l₂ i₂ j →
      h₁ = h₂ ∧ l₁ = l₂ ∧ i₁ = i₂ := by
    intro h₁ l₁ h₂ l₂ i₁ i₂ j he₁ ha₁ he₂ ha₂
    have hi : i₁ = i₂ := isInterval_unique_start hX.2 ha₁.2.2.1 ha₂.2.2.1
    subst hi
    have hm1 := ((isAssignedCopy_iff_earliest hX hL he₁).mp ha₁).2.2.2
    have hm2 := ((isAssignedCopy_iff_earliest hX hL he₂).mp ha₂).2.2.2
    have hh : h₁ = h₂ := le_antisymm (hm1 h₂ l₂ he₂ ha₂.1 ha₂.2.1) (hm2 h₁ l₁ he₁ ha₁.1 ha₁.2.1)
    subst hh
    exact ⟨rfl, isInterval_unique_end hX.1 he₁ he₂, rfl⟩
  rcases h1 with ⟨hi₁, hne₁, hno₁⟩ | ⟨l₁, i₁, j₁, he₁, hw₁, ha₁, hb₁, hm₁⟩ |
      ⟨h₀₁, i₁, j₁, hi₁, hw₁, ha₁, ha₁e, hm₁⟩ |
      ⟨h₀₁, l₀₁, i₁, j₁, i₂, j₂, he₁, hw₁, ha₁, hw₂, ha₂, hlt₁, ha₁e, hb₁, hm₁⟩ <;>
  rcases h2 with ⟨hi₂, hne₂, hno₂⟩ | ⟨l₂, i₁', j₁', he₂, hw₁', ha₁', hb₂, hm₂⟩ |
      ⟨h₀₂, i₁', j₁', hi₂, hw₁', ha₁', ha₂e, hm₂⟩ |
      ⟨h₀₂, l₀₂, i₁', j₁', i₂', j₂', he₂, hw₁', ha₁', hw₂', ha₂', hlt₂, ha₂e, hb₂, hm₂⟩
  · exact isInterval_unique_start hX.2 hi₁ hi₂
  · subst b; exact absurd (isInterval_unique_start hX.2 hi₁ ha₁'.2.2.1 ▸ hw₁') hne₁
  · have hh := isInterval_unique_start hX.2 hi₁ hi₂; subst h₀₂
    exact absurd ⟨i₁', j₁', hw₁', ha₁'⟩ hno₁
  · subst b; exact absurd (isInterval_unique_start hX.2 hi₁ ha₂'.2.2.1 ▸ hw₂') hne₁
  · subst b; exact absurd (isInterval_unique_start hX.2 hi₂ ha₁.2.2.1 ▸ hw₁) hne₂
  · rw [hb₂] at hb₁; have hj_eq : j₁ = j₁' := hb₁.symm; subst hj_eq
    exact (has_uniq_encl he₁ ha₁ he₂ ha₁').1
  · subst b; exact absurd (isInterval_unique_start hX.2 hi₂ ha₁.2.2.1 ▸ hw₁)
      (hcopy_disj hi₂ ha₁' hw₁')
  · rw [hb₂] at hb₁; have hj_eq : j₁ = j₂' := hb₁.symm; subst hj_eq
    obtain ⟨hh, hl, hi_eq⟩ := has_uniq_encl he₁ ha₁ he₂ ha₂'
    subst hh; subst hl; subst hi_eq
    have := hm₁ i₁' j₁' hw₁' ha₁'
    omega
  · have hh := isInterval_unique_start hX.2 hi₁ hi₂; rw [← hh] at hno₂
    exact absurd ⟨i₁, j₁, hw₁, ha₁⟩ hno₂
  · subst b; exact absurd (isInterval_unique_start hX.2 hi₁ ha₁'.2.2.1 ▸ hw₁')
      (hcopy_disj hi₁ ha₁ hw₁)
  · have hh := isInterval_unique_start hX.2 hi₁ hi₂; subst h₀₂
    rw [ha₁e, ha₂e]
    exact le_antisymm (hm₂ i₁ j₁ hw₁ ha₁) (hm₁ i₁' j₁' hw₁' ha₁')
  · subst b; exact absurd (isInterval_unique_start hX.2 hi₁ ha₂'.2.2.1 ▸ hw₂')
      (hcopy_disj hi₁ ha₁ hw₁)
  · subst b; exact absurd (isInterval_unique_start hX.2 hi₂ ha₂.2.2.1 ▸ hw₂) hne₂
  · rw [hb₂] at hb₁; have hj_eq : j₂ = j₁' := hb₁.symm; subst hj_eq
    obtain ⟨hh, hl, hi_eq⟩ := has_uniq_encl he₁ ha₂ he₂ ha₁'
    subst hh; subst hl; subst hi_eq
    have := hm₂ i₁ j₁ hw₁ ha₁
    omega
  · subst b; exact absurd (isInterval_unique_start hX.2 hi₂ ha₂.2.2.1 ▸ hw₂)
      (hcopy_disj hi₂ ha₁' hw₁')
  · rw [hb₂] at hb₁; have hj_eq : j₂ = j₂' := hb₁.symm; subst hj_eq
    obtain ⟨hh, hl, hi_eq⟩ := has_uniq_encl he₁ ha₂ he₂ ha₂'
    subst hh; subst hl; subst hi_eq
    rw [ha₁e, ha₂e]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hm₁ i₁' j₁' hw₁' ha₁' hlt; omega
    · have := hm₂ i₁ j₁ hw₁ ha₁ hgt; omega

/-! ### Independence of context and exact identification `B = predecessorSet X d w` (§4) -/

lemma slice_of_biSlice_prefix_eq {A : Type*} {α : ℤ → A} {a b k : ℕ} {a' b' : ℤ}
    (ha' : a' ≤ b') (hab : a ≤ b) (heq : biSlice α a' b' = biSlice α (a : ℤ) (b : ℤ))
    (hk : k ≤ (b' - a').toNat) :
    biSlice α a' (a' + k) = biSlice α (a : ℤ) ((a : ℤ) + k) := by
  have h1 := congrArg (List.take k) heq
  have hlen_eq : (b' - a').toNat = (b - a : ℤ).toNat := by
    have := congrArg List.length heq; rw [biSlice_length, biSlice_length] at this; exact this
  rw [biSlice_take α (by omega), biSlice_take α (by omega)] at h1
  exact h1

lemma isNewInterval_context_indep {A : Type*} {F X : Set (List A)}
    (hXF : X ⊆ F) (hX : IsBifixCode X) {w : List A} (hw : IsLongestInternal X w)
    {α : ℤ → A} (hα : IsBiInfFor F α)
    {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L) (hcov : HasCoverageAt F X L)
    {d : ℕ} (hdeg : HasDegree F X d)
    {a₀ b₀ a b : ℤ} (hnew : isNewInterval X w α a₀ b₀)
    (hword : biSlice α a b = biSlice α a₀ b₀) :
    isNewInterval X w α a b := by
  have hlen_ab : b - a = b₀ - a₀ := by
    have hlen_eq : (b - a).toNat = (b₀ - a₀).toNat := by
      have := congrArg List.length hword
      rw [biSlice_length, biSlice_length] at this; exact this
    have hlt₀ := isNewInterval_lt hnew
    by_cases hab : a ≤ b
    · omega
    · exfalso
      have hnil : biSlice α a b = [] := biSlice_eq_nil_of_le α (by omega)
      rw [hnil] at hword
      have hlen₀ := congrArg List.length hword.symm
      rw [biSlice_length] at hlen₀
      omega
  have hab : a < b := by have := isNewInterval_lt hnew; omega
  have hsub_eq : ∀ {i₀ j₀ : ℤ}, a₀ ≤ i₀ → i₀ ≤ j₀ → j₀ ≤ b₀ →
      biSlice α (a + (i₀ - a₀)) (a + (j₀ - a₀)) = biSlice α i₀ j₀ := by
    intro i₀ j₀ h1 h2 h3
    have := congrArg (fun u => slice u (i₀ - a₀).toNat (j₀ - a₀).toNat) hword
    rw [biSlice_slice α (by omega : a + ((j₀ - a₀).toNat : ℤ) ≤ b),
      biSlice_slice α (by omega : a₀ + ((j₀ - a₀).toNat : ℤ) ≤ b₀)] at this
    convert this using 2 <;> omega
  rcases hnew with ⟨hi₀, hne₀, hno₀⟩ | ⟨l₀, i₀, j₀, he₀, hw₀, ha₀, hb₀, hmin₀⟩ |
      ⟨h₀, i₀, j₀, he₀, hw₀, ha₀, ha₀_eq, hmax₀⟩ |
      ⟨h₀, l₀, i₁, j₁, i₂, j₂, he₀, hw₁, ha₁, hw₂, ha₂, hlt₀, ha_eq, hb_eq, hmid₀⟩
  · -- Case 1: retained codeword
    refine Or.inl ⟨⟨hab, by rw [hword]; exact hi₀.2⟩, by rw [hword]; exact hne₀, ?_⟩
    rintro ⟨i, j, hwi, hass⟩
    rw [isAssignedCopy_iff_parseCount_prefix hX hα hL hcov hdeg] at hass
    have hpre : biSlice α (a₀ + (i - a)) (a₀ + (j - a)) = biSlice α i j := by
      have := hsub_eq (i₀ := a₀ + (i - a)) (j₀ := a₀ + (j - a)) (by omega) (by have := hass.2.2.1.1; omega)
        (by have := hass.2.1; omega)
      convert this.symm using 2 <;> omega
    have htake : biSlice α a₀ (a₀ + (j - a)) = biSlice α a j := by
      have := hsub_eq (i₀ := a₀) (j₀ := a₀ + (j - a)) le_rfl (by have := hass.2.2.1.1; have := hass.1; omega)
        (by have := hass.2.1; omega)
      convert this.symm using 2 <;> omega
    apply hno₀
    refine ⟨a₀ + (i - a), a₀ + (j - a), by rwa [hpre], ?_⟩
    rw [isAssignedCopy_iff_parseCount_prefix hX hα hL hcov hdeg]
    exact ⟨by have := hass.1; omega, by have := hass.2.1; omega,
      ⟨by have := hass.2.2.1.1; omega, by rw [hpre]; exact hass.2.2.1.2⟩,
      by rw [htake]; exact hass.2.2.2⟩
  · -- Case 2: first piece `[a₀, j₀)`
    have hb_eq : b₀ = j₀ := hb₀; subst b₀
    have hw_pos : 0 < w.length := List.length_pos_iff.mpr (hX.1.1 w hw.1.1)
    have hjl₀ : j₀ < l₀ := ha₀.2.1
    obtain ⟨l, hl, _⟩ := unique_interval_start_of_coverage hX hα hL hcov a
    have hbl : b < l := by
      by_contra hle
      push Not at hle
      have hpref : biSlice α a l <+: biSlice α a₀ l₀ := by
        have hlen₀ : a₀ ≤ j₀ := by have := ha₀.1; have := ha₀.2.2.1.1; omega
        calc biSlice α a l <+: biSlice α a b := biSlice_prefix α hl.1.le hle
          _ = biSlice α a₀ j₀ := hword
          _ <+: biSlice α a₀ l₀ := biSlice_prefix α hlen₀ hjl₀.le
      have heq_l := hX.1.2 _ hl.2 _ he₀.2 hpref
      have hlen_l := congrArg List.length heq_l
      rw [biSlice_length, biSlice_length] at hlen_l
      omega
    let i : ℤ := a + (i₀ - a₀)
    have hwi : biSlice α i b = w := by
      have := hsub_eq (i₀ := i₀) (j₀ := j₀) ha₀.1.le ha₀.2.2.1.1.le le_rfl
      rw [← hw₀]
      convert this using 2; omega
    have hass : isAssignedCopy X α a l i b := by
      rw [isAssignedCopy_iff_parseCount_prefix hX hα hL hcov hdeg]
      have hass₀_pc := (isAssignedCopy_iff_parseCount_prefix hX hα hL hcov hdeg).mp ha₀
      refine ⟨by have := ha₀.1; omega, hbl, ⟨by have := ha₀.2.2.1.1; omega, by rw [hwi]; exact hw.1.1⟩,
        by rw [hword]; exact hass₀_pc.2.2.2⟩
    refine Or.inr (Or.inl ⟨l, i, b, hl, hwi, hass, rfl, ?_⟩)
    intro i' j' hw' hass'
    by_contra hlt
    push Not at hlt
    have hass'_pc := (isAssignedCopy_iff_parseCount_prefix hX hα hL hcov hdeg).mp hass'
    have hj'_lt : j' < b := by
      have := assigned_end_eq_add hass'.2.2.1.1.le hw'
      have := assigned_end_eq_add hass.2.2.1.1.le hwi
      omega
    have hpre' : biSlice α (a₀ + (i' - a)) (a₀ + (j' - a)) = w := by
      have := hsub_eq (i₀ := a₀ + (i' - a)) (j₀ := a₀ + (j' - a)) (by have := hass'.1; omega)
        (by have := hass'.2.2.1.1; omega) (by omega)
      rw [← hw']
      convert this.symm using 2 <;> omega
    have htake' : biSlice α a₀ (a₀ + (j' - a)) = biSlice α a j' := by
      have := hsub_eq (i₀ := a₀) (j₀ := a₀ + (j' - a)) le_rfl
        (by have := hass'.1; have := hass'.2.2.1.1; omega) (by omega)
      convert this.symm using 2 <;> omega
    have hass_old : isAssignedCopy X α a₀ l₀ (a₀ + (i' - a)) (a₀ + (j' - a)) := by
      rw [isAssignedCopy_iff_parseCount_prefix hX hα hL hcov hdeg]
      exact ⟨by have := hass'.1; omega, by omega,
        ⟨by have := hass'.2.2.1.1; omega, by rw [hpre']; exact hw.1.1⟩,
        by rw [htake']; exact hass'_pc.2.2.2⟩
    have := hmin₀ (a₀ + (i' - a)) (a₀ + (j' - a)) hpre' hass_old
    omega
  · -- Case 3: last piece `[i₀, b₀)`
    have ha_eq' : a₀ = i₀ := ha₀_eq; subst a₀
    have hh₀ : h₀ < i₀ := ha₀.1
    obtain ⟨h, hh, _⟩ := unique_interval_end_of_coverage hX hα hL hcov b
    have hha : h < a := by
      by_contra hle
      push Not at hle
      have hsuf : biSlice α h b <:+ biSlice α h₀ b₀ := by
        have hlen₀ : i₀ ≤ b₀ := by have := ha₀.2.1; have := ha₀.2.2.1.1; omega
        calc biSlice α h b <:+ biSlice α a b := biSlice_suffix α hle hh.1.le
          _ = biSlice α i₀ b₀ := hword
          _ <:+ biSlice α h₀ b₀ := biSlice_suffix α hh₀.le hlen₀
      have heq_h := hX.2.2 _ hh.2 _ he₀.2 hsuf
      have hlen_h := congrArg List.length heq_h
      rw [biSlice_length, biSlice_length] at hlen_h
      omega
    let j : ℤ := a + (j₀ - i₀)
    have hwj : biSlice α a j = w := by
      have := hsub_eq (i₀ := i₀) (j₀ := j₀) le_rfl ha₀.2.2.1.1.le ha₀.2.1.le
      rw [← hw₀]
      convert this using 2; omega
    have hjb : j < b := by have := ha₀.2.1; omega
    have hij_int : isInterval X α a j := ⟨by have := ha₀.2.2.1.1; omega, by rw [hwj]; exact hw.1.1⟩
    have hass : isAssignedCopy X α h b a j := by
      rw [isAssignedCopy_iff_parseCount_suffix hX hw hα hL hcov hdeg hh hha hjb hij_int hwj]
      have hass₀_pc := (isAssignedCopy_iff_parseCount_suffix hX hw hα hL hcov hdeg he₀ hh₀ ha₀.2.1 ha₀.2.2.1 hw₀).mp ha₀
      rw [hword]; exact hass₀_pc
    refine Or.inr (Or.inr (Or.inl ⟨h, a, j, hh, hwj, hass, rfl, ?_⟩))
    intro i' j' hw' hass'
    by_contra hlt
    push Not at hlt
    have hass'_pc := (isAssignedCopy_iff_parseCount_suffix hX hw hα hL hcov hdeg hh hass'.1 hass'.2.1 hass'.2.2.1 hw').mp hass'
    have hpre' : biSlice α (i₀ + (i' - a)) (i₀ + (j' - a)) = w := by
      have := hsub_eq (i₀ := i₀ + (i' - a)) (j₀ := i₀ + (j' - a)) (by omega)
        (by have := hass'.2.2.1.1; omega) (by have := hass'.2.1; omega)
      rw [← hw']
      convert this.symm using 2 <;> omega
    have hdrop' : biSlice α (i₀ + (i' - a)) b₀ = biSlice α i' b := by
      have := hsub_eq (i₀ := i₀ + (i' - a)) (j₀ := b₀) (by have := hass'.1; omega)
        (by have := hass'.2.1; have := hass'.2.2.1.1; omega) le_rfl
      convert this.symm using 2 <;> omega
    have hij'_old : isInterval X α (i₀ + (i' - a)) (i₀ + (j' - a)) :=
      ⟨by have := hass'.2.2.1.1; omega, by rw [hpre']; exact hw.1.1⟩
    have hass_old : isAssignedCopy X α h₀ b₀ (i₀ + (i' - a)) (i₀ + (j' - a)) := by
      rw [isAssignedCopy_iff_parseCount_suffix hX hw hα hL hcov hdeg he₀ (by omega)
        (by have := hass'.2.1; omega) hij'_old hpre']
      rw [hdrop']; exact hass'_pc
    have := hmax₀ (i₀ + (i' - a)) (i₀ + (j' - a)) hpre' hass_old
    omega
  · -- Case 4: middle piece `[i₁, j₂)` — common enclosure set argument!
    have ha_eq' : a₀ = i₁ := ha_eq; have hb_eq' : b₀ = j₂ := hb_eq; subst a₀; subst b₀
    have h1_lt : i₁ < j₁ := ha₁.2.2.1.1
    have h2_lt : i₂ < j₂ := ha₂.2.2.1.1
    have hj₁_lt_j₂ : j₁ < j₂ := by
      have e1 := assigned_end_eq_add h1_lt.le hw₁
      have e2 := assigned_end_eq_add h2_lt.le hw₂
      omega
    have h_encl_eq_r : enclCount X α i₁ j₂ = enclCount X α i₁ j₁ := by
      have hsub_e : enclosures X α i₁ j₂ ⊆ enclosures X α i₁ j₁ := by
        rintro ⟨h', l'⟩ ⟨h'i, hl', hi'⟩
        exact ⟨h'i, by omega, hi'⟩
      have hsup_e : enclosures X α i₁ j₁ ⊆ enclosures X α i₁ j₂ := by
        rintro ⟨h', l'⟩ ⟨h'i, hl', hi'⟩
        refine ⟨h'i, ?_, hi'⟩
        have hmin₁ := ((isAssignedCopy_iff_earliest hX hL he₀).mp ha₁).2.2.2
        have hle := hmin₁ h' l' hi' h'i hl'
        rcases eq_or_lt_of_le hle with rfl | hlt
        · have := isInterval_unique_end hX.1 hi' he₀
          subst this; exact ha₂.2.1
        · have hlinv := no_inversion_of_longestInternal hX hw ha₁.2.2.1 hw₁ he₀ ha₁.1 ha₁.2.1 hi' h'i hl' hlt
          have := ha₂.2.1
          omega
      rw [enclCount, enclCount, Set.Subset.antisymm hsub_e hsup_e]
    have hpc_eq : parseCount X (biSlice α i₁ j₂) = parseCount X w := by
      have h1 := enclCount_add_parseCount_eq_degree hX hα hL hcov hdeg h1_lt.le
      have h2 := enclCount_add_parseCount_eq_degree hX hα hL hcov hdeg (by omega : i₁ ≤ j₂)
      rw [hw₁] at h1
      omega
    let j₁' : ℤ := a + (j₁ - i₁)
    let i₂' : ℤ := a + (i₂ - i₁)
    have hw₁' : biSlice α a j₁' = w := by
      have := hsub_eq (i₀ := i₁) (j₀ := j₁) le_rfl h1_lt.le hj₁_lt_j₂.le
      rw [← hw₁]; convert this using 2; omega
    have hw₂' : biSlice α i₂' b = w := by
      have := hsub_eq (i₀ := i₂) (j₀ := j₂) hlt₀.le h2_lt.le le_rfl
      rw [← hw₂]; convert this using 2; omega
    have hi₁'_int : isInterval X α a j₁' := ⟨by omega, by rw [hw₁']; exact hw.1.1⟩
    have hi₂'_int : isInterval X α i₂' b := ⟨by omega, by rw [hw₂']; exact hw.1.1⟩
    have hfin_ab : (enclosures X α a b).Finite := enclosures_finite_of_le (α := α) hL hab.le
    have hfin_1 : (enclosures X α a j₁').Finite := enclosures_finite_of_le (α := α) hL (by omega)
    have hfin_2 : (enclosures X α i₂' b).Finite := enclosures_finite_of_le (α := α) hL (by omega)
    have hsub1 : enclosures X α a b ⊆ enclosures X α a j₁' :=
      fun ⟨h', l'⟩ ⟨h'a, bl', hi'⟩ => ⟨h'a, by omega, hi'⟩
    have hsub2 : enclosures X α a b ⊆ enclosures X α i₂' b :=
      fun ⟨h', l'⟩ ⟨h'a, bl', hi'⟩ => ⟨by omega, bl', hi'⟩
    have hcard_ab : enclCount X α a b = d - parseCount X w := by
      rw [enclCount_eq_sub_parseCount hX hα hL hcov hdeg hab.le, hword, hpc_eq]
    have hcard_1 : enclCount X α a j₁' = d - parseCount X w := by
      rw [enclCount_eq_sub_parseCount hX hα hL hcov hdeg (by omega), hw₁']
    have hcard_2 : enclCount X α i₂' b = d - parseCount X w := by
      rw [enclCount_eq_sub_parseCount hX hα hL hcov hdeg (by omega), hw₂']
    have heq1 : enclosures X α a b = enclosures X α a j₁' :=
      Set.eq_of_subset_of_ncard_le hsub1 (by rw [← enclCount, ← enclCount, hcard_ab, hcard_1]) hfin_1
    have heq2 : enclosures X α a b = enclosures X α i₂' b :=
      Set.eq_of_subset_of_ncard_le hsub2 (by rw [← enclCount, ← enclCount, hcard_ab, hcard_2]) hfin_2
    have hpos1 : 0 < enclCount X α a j₁' := by
      rw [hcard_1]
      have := parseCount_internal_lt_degree hXF hX hα hL hcov hdeg hw.1
      omega
    obtain ⟨⟨h, l⟩, ⟨he, hass₁⟩, _⟩ := exists_unique_assigned_enclosure hX hL hi₁'_int hpos1
    have hhl_mem : (h, l) ∈ enclosures X α a b := by
      rw [heq1]; exact ⟨hass₁.1, hass₁.2.1, he⟩
    have hass₂ : isAssignedCopy X α h l i₂' b := by
      rw [isAssignedCopy_iff_earliest hX hL he]
      refine ⟨by have := hhl_mem.1; omega, hhl_mem.2.1, hi₂'_int, fun h' l' hi' h'i bl' => ?_⟩
      have hm2 : (h', l') ∈ enclosures X α a b := by rw [heq2]; exact ⟨h'i, bl', hi'⟩
      have hm1 : (h', l') ∈ enclosures X α a j₁' := heq1 ▸ hm2
      exact ((isAssignedCopy_iff_earliest hX hL he).mp hass₁).2.2.2 h' l' hi' hm1.1 hm1.2.1
    refine Or.inr (Or.inr (Or.inr ⟨h, l, a, j₁', i₂', b, he, hw₁', hass₁, hw₂', hass₂,
      by omega, rfl, rfl, ?_⟩))
    intro i' j' hw' hass' hlt'
    by_contra hlt_i₂
    push Not at hlt_i₂
    have hj'_lt : j' < b := by
      have e1 := assigned_end_eq_add hass'.2.2.1.1.le hw'
      have e2 := assigned_end_eq_add hi₂'_int.1.le hw₂'
      omega
    have hpre' : biSlice α (i₁ + (i' - a)) (i₁ + (j' - a)) = w := by
      have := hsub_eq (i₀ := i₁ + (i' - a)) (j₀ := i₁ + (j' - a)) (by omega)
        (by have := hass'.2.2.1.1; omega) (by omega)
      rw [← hw']; convert this.symm using 2 <;> omega
    have hmid_int : isInterval X α (i₁ + (i' - a)) (i₁ + (j' - a)) :=
      ⟨by have := hass'.2.2.1.1; omega, by rw [hpre']; exact hw.1.1⟩
    have hfin_m : (enclosures X α (i₁ + (i' - a)) (i₁ + (j' - a))).Finite :=
      enclosures_finite_of_le (α := α) hL hmid_int.1.le
    have hsub_m : enclosures X α i₁ j₂ ⊆ enclosures X α (i₁ + (i' - a)) (i₁ + (j' - a)) :=
      fun ⟨h', l'⟩ ⟨h'i, hl', hi'⟩ => ⟨by omega, by omega, hi'⟩
    have hcard_m : enclCount X α (i₁ + (i' - a)) (i₁ + (j' - a)) = enclCount X α i₁ j₂ := by
      rw [enclCount_eq_sub_parseCount hX hα hL hcov hdeg hmid_int.1.le, hpre',
        h_encl_eq_r, enclCount_eq_sub_parseCount hX hα hL hcov hdeg h1_lt.le, hw₁]
    have heq_m : enclosures X α i₁ j₂ = enclosures X α (i₁ + (i' - a)) (i₁ + (j' - a)) :=
      Set.eq_of_subset_of_ncard_le hsub_m (by rw [← enclCount, ← enclCount, hcard_m]) hfin_m
    have hass_m : isAssignedCopy X α h₀ l₀ (i₁ + (i' - a)) (i₁ + (j' - a)) := by
      rw [isAssignedCopy_iff_earliest hX hL he₀]
      refine ⟨by have := ha₁.1; omega, by have := ha₂.2.1; omega, hmid_int, fun h' l' hi' h'i jl' => ?_⟩
      have hm1 : (h', l') ∈ enclosures X α i₁ j₂ := heq_m.symm ▸ ⟨h'i, jl', hi'⟩
      have hm2 : (h', l') ∈ enclosures X α i₁ j₁ := ⟨hm1.1, lt_trans hj₁_lt_j₂ hm1.2.1, hm1.2.2⟩
      exact ((isAssignedCopy_iff_earliest hX hL he₀).mp ha₁).2.2.2 h' l' hi' hm2.1 hm2.2.1
    have := hmid₀ (i₁ + (i' - a)) (i₁ + (j' - a)) hpre' hass_m (by omega)
    omega

/-! ### Identification with `predecessorSet`, properties of `B`, and `M_w(B) = X` -/

lemma isNewInterval_iff_mem_predecessorSet {A : Type*} {F X : Set (List A)}
    (hXF : X ⊆ F) (hX : IsBifixCode X) {w : List A} (hw : IsLongestInternal X w)
    {α : ℤ → A} (hα : IsBiInfFor F α)
    {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L) (hcov : HasCoverageAt F X L)
    {d : ℕ} (hdeg : HasDegree F X d) {a b : ℤ} :
    isNewInterval X w α a b ↔ a < b ∧ biSlice α a b ∈ predecessorSet X d w := by
  have hmem_of_new : ∀ {a₀ b₀ : ℤ}, isNewInterval X w α a₀ b₀ →
      biSlice α a₀ b₀ ∈ predecessorSet X d w := by
    intro a₀ b₀ hn
    have hlt := isNewInterval_lt hn
    have hw_pos : 0 < w.length := List.length_pos_iff.mpr (hX.1.1 w hw.1.1)
    have hslice_x : ∀ {h₀ l₀ s₀ e₀ : ℤ}, h₀ ≤ s₀ → s₀ < e₀ → e₀ ≤ l₀ →
        slice (biSlice α h₀ l₀) (s₀ - h₀).toNat (e₀ - h₀).toNat = biSlice α s₀ e₀ := by
      intro h₀ l₀ s₀ e₀ h1 h2 h3
      rw [biSlice_slice α (by omega)]
      congr 1 <;> omega
    have hoff_eq : ∀ {h₀ l₀ i j : ℤ}, h₀ < i → j < l₀ → i < j → biSlice α i j = w →
        isInternalOffset (biSlice α h₀ l₀) w (i - h₀).toNat := by
      intro h₀ l₀ i j h1 h2 h3 hwi
      have hlen_w : j - i = w.length := by
        have := congrArg List.length hwi; rw [biSlice_length] at this; omega
      refine ⟨by omega, by rw [biSlice_length]; omega, ?_⟩
      rw [biSlice_slice α (by omega)]
      convert hwi using 2 <;> omega
    have htake_eq : ∀ {h₀ l₀ i j : ℤ}, h₀ < i → j < l₀ → i < j → biSlice α i j = w →
        (biSlice α h₀ l₀).take ((i - h₀).toNat + w.length) = biSlice α h₀ j := by
      intro h₀ l₀ i j h1 h2 h3 hwi
      have hlen_w : j - i = w.length := by
        have := congrArg List.length hwi; rw [biSlice_length] at this; omega
      rw [biSlice_take α (by omega)]
      congr 1; omega
    have hoff_to_int : ∀ {h₀ l₀ : ℤ} {k : ℕ}, isInterval X α h₀ l₀ →
        isInternalOffset (biSlice α h₀ l₀) w k →
        h₀ < h₀ + k ∧ (h₀ + k + w.length) < l₀ ∧
        biSlice α (h₀ + k) (h₀ + k + w.length) = w := by
      intro h₀ l₀ k he ⟨hk1, hk2, hks⟩
      rw [biSlice_length] at hk2
      rw [biSlice_slice α (by omega)] at hks
      exact ⟨by omega, by omega, by convert hks using 2; omega⟩
    rcases hn with ⟨hi, hne, hno⟩ | ⟨l₀, i₁, j₁, he, hw₁, ha₁, hb_eq, hm₁⟩ |
        ⟨h₀, i₁, j₁, he, hw₁, ha₁, ha_eq, hm₁⟩ |
        ⟨h₀, l₀, i₁, j₁, i₂, j₂, he, hw₁, ha₁, hw₂, ha₂, hlt₁₂, ha_eq, hb_eq, hm₁⟩
    · -- retained
      refine ⟨biSlice α a₀ b₀, hi.2, hne, 0, (b₀ - a₀).toNat, by omega, by rw [biSlice_length],
        by rw [← biSlice_length α, slice_all], Or.inl rfl, Or.inl rfl, Or.inl (by simp [biSlice_length]), ?_⟩
      intro k hk0 hke hkoff hpc
      obtain ⟨h1, h2, hkw⟩ := hoff_to_int hi hkoff
      have htake : (biSlice α a₀ b₀).take (k + w.length) = biSlice α a₀ (a₀ + k + w.length) := by
        rw [biSlice_take α (by omega)]; congr 1; omega
      rw [htake] at hpc
      have hass : isAssignedCopy X α a₀ b₀ (a₀ + k) (a₀ + k + w.length) :=
        (isAssignedCopy_iff_parseCount_prefix hX hα hL hcov hdeg).mpr
          ⟨h1, h2, ⟨by omega, by rw [hkw]; exact hw.1.1⟩, hpc⟩
      exact hno ⟨a₀ + k, a₀ + k + w.length, hkw, hass⟩
    · -- first piece
      rw [hb_eq]
      have hne_w : biSlice α a₀ l₀ ≠ w := fun heq => by
        have h1 := congrArg List.length hw₁; have h2 := congrArg List.length heq
        rw [biSlice_length] at h1 h2; have := ha₁.1; have := ha₁.2.1; have := ha₁.2.2.1.1; omega
      have hlen_w : j₁ - i₁ = w.length := assigned_end_eq_add ha₁.2.2.1.1.le hw₁ |> fun h => by omega
      have hpc₁ := ((isAssignedCopy_iff_parseCount_prefix hX hα hL hcov hdeg).mp ha₁).2.2.2
      refine ⟨biSlice α a₀ l₀, he.2, hne_w, 0, (j₁ - a₀).toNat, by omega,
        by rw [biSlice_length]; have := ha₁.2.1; omega,
        by have hle : a₀ + ↑(j₁ - a₀).toNat ≤ l₀ := by have := ha₁.2.1; omega
           rw [slice, List.drop_zero, Nat.sub_zero, biSlice_take α hle]; congr 1; have := ha₁.1; have := ha₁.2.2.1.1; omega,
        Or.inl rfl,
        Or.inl rfl,
        Or.inr ⟨by have := ha₁.1; omega,
          by convert hoff_eq ha₁.1 ha₁.2.1 ha₁.2.2.1.1 hw₁ using 2; omega,
          by have hle : a₀ + ↑(j₁ - a₀).toNat ≤ l₀ := by have := ha₁.2.1; omega
             rw [biSlice_take α hle]; rw [show a₀ + ↑(j₁ - a₀).toNat = j₁ by have := ha₁.1; have := ha₁.2.2.1.1; omega]; exact hpc₁⟩, ?_⟩
      intro k hk0 hke hkoff hpc
      obtain ⟨h1, h2, hkw⟩ := hoff_to_int he hkoff
      have htake : (biSlice α a₀ l₀).take (k + w.length) = biSlice α a₀ (a₀ + k + w.length) := by
        rw [biSlice_take α (by omega)]; congr 1; omega
      rw [htake] at hpc
      have hass : isAssignedCopy X α a₀ l₀ (a₀ + k) (a₀ + k + w.length) :=
        (isAssignedCopy_iff_parseCount_prefix hX hα hL hcov hdeg).mpr
          ⟨h1, h2, ⟨by omega, by rw [hkw]; exact hw.1.1⟩, hpc⟩
      have := hm₁ (a₀ + k) (a₀ + k + w.length) hkw hass
      omega
    · -- last piece
      rw [ha_eq]
      have hne_w : biSlice α h₀ b₀ ≠ w := fun heq => by
        have h1 := congrArg List.length hw₁; have h2 := congrArg List.length heq
        rw [biSlice_length] at h1 h2; have := ha₁.1; have := ha₁.2.1; have := ha₁.2.2.1.1; omega
      have hpc₁ := ((isAssignedCopy_iff_parseCount_prefix hX hα hL hcov hdeg).mp ha₁).2.2.2
      refine ⟨biSlice α h₀ b₀, he.2, hne_w, (i₁ - h₀).toNat, (b₀ - h₀).toNat,
        by have := ha₁.1; have := ha₁.2.1; have := ha₁.2.2.1.1; omega, by rw [biSlice_length],
        (hslice_x ha₁.1.le (by have := ha₁.2.1; have := ha₁.2.2.1.1; omega) le_rfl).symm,
        Or.inr (Or.inl (by simp [biSlice_length])),
        Or.inr ⟨hoff_eq ha₁.1 ha₁.2.1 ha₁.2.2.1.1 hw₁,
          by rw [htake_eq ha₁.1 ha₁.2.1 ha₁.2.2.1.1 hw₁]; exact hpc₁⟩,
        Or.inl (by simp [biSlice_length]), ?_⟩
      intro k hk1 hke hkoff hpc
      obtain ⟨h1, h2, hkw⟩ := hoff_to_int he hkoff
      have htake : (biSlice α h₀ b₀).take (k + w.length) = biSlice α h₀ (h₀ + k + w.length) := by
        rw [biSlice_take α (by omega)]; congr 1; omega
      rw [htake] at hpc
      have hass : isAssignedCopy X α h₀ b₀ (h₀ + k) (h₀ + k + w.length) :=
        (isAssignedCopy_iff_parseCount_prefix hX hα hL hcov hdeg).mpr
          ⟨h1, h2, ⟨by omega, by rw [hkw]; exact hw.1.1⟩, hpc⟩
      have := hm₁ (h₀ + k) (h₀ + k + w.length) hkw hass
      omega
    · -- middle piece
      rw [ha_eq, hb_eq]
      have hne_w : biSlice α h₀ l₀ ≠ w := fun heq => by
        have h1 := congrArg List.length hw₁; have h2 := congrArg List.length heq
        rw [biSlice_length] at h1 h2; have := ha₁.1; have := ha₁.2.1; have := ha₁.2.2.1.1; omega
      have hlen_w₂ : j₂ - i₂ = w.length := assigned_end_eq_add ha₂.2.2.1.1.le hw₂ |> fun h => by omega
      have hpc₁ := ((isAssignedCopy_iff_parseCount_prefix hX hα hL hcov hdeg).mp ha₁).2.2.2
      have hpc₂ := ((isAssignedCopy_iff_parseCount_prefix hX hα hL hcov hdeg).mp ha₂).2.2.2
      have hlen_w₁ : j₁ - i₁ = w.length := assigned_end_eq_add ha₁.2.2.1.1.le hw₁ |> fun h => by omega
      refine ⟨biSlice α h₀ l₀, he.2, hne_w, (i₁ - h₀).toNat, (j₂ - h₀).toNat,
        by have := ha₁.1; have := ha₂.2.2.1.1; omega, by rw [biSlice_length]; have := ha₂.2.1; omega,
        (hslice_x ha₁.1.le (by have := ha₂.2.2.1.1; omega) ha₂.2.1.le).symm,
        Or.inr (Or.inr (by have := ha₁.1; have := ha₂.2.2.1.1; omega)),
        Or.inr ⟨hoff_eq ha₁.1 ha₁.2.1 ha₁.2.2.1.1 hw₁,
          by rw [htake_eq ha₁.1 ha₁.2.1 ha₁.2.2.1.1 hw₁]; exact hpc₁⟩,
        Or.inr ⟨by have := ha₂.1; omega,
          by convert hoff_eq ha₂.1 ha₂.2.1 ha₂.2.2.1.1 hw₂ using 2; omega,
          by have hle : h₀ + ↑(j₂ - h₀).toNat ≤ l₀ := by have := ha₁.1; have := ha₂.2.1; have := ha₂.2.2.1.1; omega
             rw [biSlice_take α hle]; rw [show h₀ + ↑(j₂ - h₀).toNat = j₂ by have := ha₁.1; have := ha₂.2.2.1.1; omega]; exact hpc₂⟩, ?_⟩
      intro k hk1 hke hkoff hpc
      obtain ⟨h1, h2, hkw⟩ := hoff_to_int he hkoff
      have htake : (biSlice α h₀ l₀).take (k + w.length) = biSlice α h₀ (h₀ + k + w.length) := by
        rw [biSlice_take α (by omega)]; congr 1; omega
      rw [htake] at hpc
      have hass : isAssignedCopy X α h₀ l₀ (h₀ + k) (h₀ + k + w.length) :=
        (isAssignedCopy_iff_parseCount_prefix hX hα hL hcov hdeg).mpr
          ⟨h1, h2, ⟨by omega, by rw [hkw]; exact hw.1.1⟩, hpc⟩
      have := hm₁ (h₀ + k) (h₀ + k + w.length) hkw hass (by omega)
      omega
  constructor
  · intro hn
    exact ⟨isNewInterval_lt hn, hmem_of_new hn⟩
  · rintro ⟨hab, x, hxX, hxne, s, e, hse, hex, hpeq, hmid_ok, hstart, hend, hno⟩
    obtain ⟨h₀, l₀, hhl₀, hxl₀⟩ := exists_biSlice_of_mem hα (hXF hxX)
    have he₀ : isInterval X α h₀ l₀ := ⟨by have := List.length_pos_iff.mpr (hX.1.1 x hxX); have := congrArg List.length hxl₀; rw [biSlice_length] at this; omega, by rwa [hxl₀]⟩
    have hword : biSlice α a b = biSlice α (h₀ + s) (h₀ + e) := by
      rw [hpeq, ← hxl₀, biSlice_slice α (by rw [← hxl₀, biSlice_length] at hex; omega)]
    have hnew₀ : isNewInterval X w α (h₀ + s) (h₀ + e) := by
      have hoff_ass : ∀ {k : ℕ}, isInternalOffset x w k →
          parseCount X (x.take (k + w.length)) = d →
          biSlice α (h₀ + k) (h₀ + k + w.length) = w ∧
          isAssignedCopy X α h₀ l₀ (h₀ + k) (h₀ + k + w.length) := by
        intro k ⟨hk1, hk2, hks⟩ hpc
        have hlen_l : (l₀ - h₀).toNat = x.length := by rw [← hxl₀, biSlice_length]
        have hkw : biSlice α (h₀ + k) (h₀ + k + w.length) = w := by
          have hle : h₀ + ↑(k + w.length) ≤ l₀ := by omega
          have h := biSlice_slice α (h := h₀) (l := l₀) (i := k) (j := k + w.length) hle
          rw [hxl₀, hks] at h; rw [Nat.cast_add, ← add_assoc] at h; exact h.symm
        have htk : biSlice α h₀ (h₀ + k + w.length) = x.take (k + w.length) := by
          have hle : h₀ + ↑(k + w.length) ≤ l₀ := by omega
          have h := biSlice_take α (h := h₀) (l := l₀) (k := k + w.length) hle
          rw [hxl₀] at h; rw [Nat.cast_add, ← add_assoc] at h; exact h.symm
        refine ⟨hkw, (isAssignedCopy_iff_parseCount_prefix hX hα hL hcov hdeg).mpr
          ⟨by omega, by omega, ⟨by have := List.length_pos_iff.mpr (hX.1.1 w hw.1.1); omega,
            by rw [hkw]; exact hw.1.1⟩, by rwa [htk]⟩⟩
      have hno_ass : ∀ {i' j' : ℤ}, biSlice α i' j' = w → isAssignedCopy X α h₀ l₀ i' j' →
          h₀ + s < i' → j' < h₀ + e → False := by
        intro i' j' hkw hass hi' hj'
        have hlen_w : j' - i' = w.length := assigned_end_eq_add hass.2.2.1.1.le hkw |> fun h => by omega
        have hlen_l : (l₀ - h₀).toNat = x.length := by rw [← hxl₀, biSlice_length]
        let k := (i' - h₀).toNat
        have hkoff : isInternalOffset x w k := by
          refine ⟨by have := hass.1; omega, by have := hass.2.1; omega, ?_⟩
          rw [← hxl₀, biSlice_slice α (by have := hass.2.1; omega)]
          have hlen_kw : j' - i' = w.length := assigned_end_eq_add hass.2.2.1.1.le hkw |> fun h => by omega
          have hkw_len : (biSlice α i' j').length = w.length := congrArg List.length hkw
          rw [← hkw]; congr 1 <;> omega
        have hpc := ((isAssignedCopy_iff_parseCount_prefix hX hα hL hcov hdeg).mp hass).2.2.2
        have htk : x.take (k + w.length) = biSlice α h₀ j' := by
          have hle : h₀ + ↑(k + w.length) ≤ l₀ := by have := hass.2.1; omega
          have h := biSlice_take α (h := h₀) (l := l₀) (k := k + w.length) hle
          rw [hxl₀] at h; rw [h]; congr 1; omega
        exact hno k (by omega) (by omega) hkoff (by rw [htk]; exact hpc)
      rcases hstart with hs0 | ⟨hs_off, hs_pc⟩ <;>
      rcases hend with he_len | ⟨hwle, he_off, he_pc⟩
      · -- retained
        have hs' : h₀ + s = h₀ := by omega
        have he' : h₀ + e = l₀ := by
          have hlen_l : (l₀ - h₀).toNat = x.length := by rw [← hxl₀, biSlice_length]
          omega
        rw [hs', he']
        refine Or.inl ⟨he₀, by rwa [hxl₀], ?_⟩
        rintro ⟨i', j', hkw, hass⟩
        exact hno_ass hkw hass (by rw [hs']; exact hass.1) (by rw [he']; exact hass.2.1)
      · -- first piece
        obtain ⟨hkw, hass⟩ := hoff_ass he_off (by simpa [Nat.sub_add_cancel hwle] using he_pc)
        have hlen_l : (l₀ - h₀).toNat = x.length := by rw [← hxl₀, biSlice_length]
        have heq_e : h₀ + (e - w.length : ℕ) + w.length = h₀ + e := by omega
        have hs' : h₀ + s = h₀ := by omega
        rw [hs']
        refine Or.inr (Or.inl ⟨l₀, h₀ + (e - w.length : ℕ), h₀ + e, he₀,
          by rwa [heq_e] at hkw, by rwa [heq_e] at hass, rfl, ?_⟩)
        intro i' j' hkw' hass'
        by_contra hlt
        push Not at hlt
        have := assigned_end_eq_add hass'.2.2.1.1.le hkw'
        exact hno_ass hkw' hass' (by rw [hs']; exact hass'.1) (by omega)
      · -- last piece
        obtain ⟨hkw, hass⟩ := hoff_ass hs_off hs_pc
        have hlen_l : (l₀ - h₀).toNat = x.length := by rw [← hxl₀, biSlice_length]
        have he' : h₀ + e = l₀ := by omega
        rw [he']
        refine Or.inr (Or.inr (Or.inl ⟨h₀, h₀ + s, h₀ + s + w.length, he₀, hkw, hass, rfl, ?_⟩))
        intro i' j' hkw' hass'
        by_contra hgt
        push Not at hgt
        exact hno_ass hkw' hass' (by omega) (by rw [he']; exact hass'.2.1)
      · -- middle piece
        obtain ⟨hkw₁, hass₁⟩ := hoff_ass hs_off hs_pc
        obtain ⟨hkw₂, hass₂⟩ := hoff_ass he_off (by simpa [Nat.sub_add_cancel hwle] using he_pc)
        have heq_e : h₀ + (e - w.length : ℕ) + w.length = h₀ + e := by omega
        have hkw₂' : biSlice α (h₀ + (e - w.length : ℕ)) (h₀ + e) = w := by rwa [heq_e] at hkw₂
        have hass₂' : isAssignedCopy X α h₀ l₀ (h₀ + (e - w.length : ℕ)) (h₀ + e) := by
          rwa [heq_e] at hass₂
        have hlt₁₂ : h₀ + s < h₀ + (e - w.length : ℕ) := by
          rcases hmid_ok with hs0 | he_len | hlt_m
          · exact absurd hs0 (by have := hs_off.1; omega)
          · exact absurd he_len (by have := he_off.2.1; omega)
          · omega
        refine Or.inr (Or.inr (Or.inr ⟨h₀, l₀, h₀ + s, h₀ + s + w.length,
          h₀ + (e - w.length : ℕ), h₀ + e, he₀, hkw₁, hass₁, hkw₂', hass₂',
          hlt₁₂, rfl, rfl, ?_⟩))
        intro i' j' hkw' hass' hlt'
        by_contra hlt_i₂
        push Not at hlt_i₂
        have := assigned_end_eq_add hass'.2.2.1.1.le hkw'
        exact hno_ass hkw' hass' hlt' (by omega)
    exact isNewInterval_context_indep hXF hX hw hα hL hcov hdeg hnew₀ hword

lemma predecessor_props {A : Type*} [Fintype A] {F X : Set (List A)}
    (hF : IsRecurrentFactorial F) (hlet : HasLetter F)
    (hfin : X.Finite) (hmax : IsMaximalBifixIn F X)
    {d : ℕ} (hdeg : HasDegree F X d)
    {w : List A} (hw : IsLongestInternal X w) :
    let B := predecessorSet X d w
    B.Finite ∧
    (∀ p ∈ B, ∃ x ∈ X, p <:+: x) ∧
    IsMaximalBifixIn F B ∧
    HasDegree F B d ∧
    IsProperInternal B w ∧
    modifiedMove F B w = X := by
  intro B
  obtain ⟨L, hLpos, hL⟩ := maxLen_pos_of_maximal_hasLetter hlet hfin hmax
  have hcov : HasCoverageAt F X L := hasCoverage_of_maximal hF hmax hL hLpos
  obtain ⟨α, hα⟩ := exists_biInfFor hF hlet
  have hXF : X ⊆ F := hmax.1.1
  have hX : IsBifixCode X := hmax.1.2
  have hnew_iff : ∀ a b : ℤ, isNewInterval X w α a b ↔ a < b ∧ biSlice α a b ∈ B :=
    fun a b => isNewInterval_iff_mem_predecessorSet hXF hX hw hα hL hcov hdeg
  have hfac : ∀ p ∈ B, ∃ x ∈ X, p <:+: x := by
    rintro p ⟨x, hxX, _, s, e, hse, hex, rfl, _, _, _, _⟩
    exact ⟨x, hxX, slice_isInfix x hse.le hex⟩
  have hBfin : B.Finite := by
    let S : Set (List A) := {p | ∃ x ∈ X, p.length ≤ x.length}
    have hSfin : S.Finite := by
      have hsub : S ⊆ {p : List A | p.length ≤ L} := by
        rintro p ⟨x, hxX, hp⟩; exact le_trans hp (hL x hxX)
      have hfinL : {p : List A | p.length ≤ L}.Finite := by
        have hmap : {p : List A | p.length ≤ L} ⊆
            ⋃ k ∈ Finset.range (L + 1), {p : List A | p.length = k} := by
          intro p hp
          exact Set.mem_biUnion (Finset.mem_range.mpr (by change p.length ≤ L at hp; omega)) rfl
        have hfin_bi : ∀ (T : Finset ℕ) (f : ℕ → Set (List A)), (∀ k ∈ T, (f k).Finite) →
            (⋃ k ∈ T, f k).Finite := by
          intro T f hf
          induction T using Finset.induction_on with
          | empty => simp
          | @insert k s hks ih =>
            rw [Finset.set_biUnion_insert]
            exact (hf k (Finset.mem_insert_self _ _)).union (ih fun m hm => hf m (Finset.mem_insert_of_mem hm))
        refine (hfin_bi (Finset.range (L + 1)) (fun k => {p : List A | p.length = k}) fun k _ => ?_).subset hmap
        have : Finite {p : List A | p.length = k} :=
          Finite.of_equiv (Fin k → A)
            { toFun := fun f => ⟨List.ofFn f, List.length_ofFn⟩
              invFun := fun p => fun i => p.1[i.1]'(by rw [p.2]; exact i.2)
              left_inv := fun f => funext fun i => by simp
              right_inv := fun p => Subtype.ext (List.ext_getElem (by simp [show p.1.length = k from p.2]) fun i hi1 hi2 => by simp) }
        exact Set.toFinite _
      exact hfinL.subset hsub
    exact hSfin.subset fun p hp => by
      obtain ⟨x, hxX, hinf⟩ := hfac p hp
      exact ⟨x, hxX, hinf.length_le⟩
  have hBF : B ⊆ F := fun p hp => by
    obtain ⟨x, hxX, hinf⟩ := hfac p hp
    exact hF.2.1 (hXF hxX) hinf
  have hBne : ∀ p ∈ B, p ≠ [] := by
    rintro p ⟨x, _, _, s, e, hse, hex, rfl, _, _, _, _⟩ heq
    have hlen := congrArg List.length heq
    rw [slice_length x hex, List.length_nil] at hlen
    omega
  have hB_bifix : IsBifixCode B := by
    refine ⟨⟨hBne, ?_⟩, ⟨hBne, ?_⟩⟩
    · intro p₁ hp₁ p₂ hp₂ ⟨t, ht⟩
      obtain ⟨a, b₂, hab₂, hbp₂⟩ := exists_biSlice_of_mem hα (hBF hp₂)
      have hb₁_le : a + p₁.length ≤ b₂ := by
        have := congrArg List.length ht; rw [← hbp₂, biSlice_length, List.length_append] at this; omega
      have hbp₁ : biSlice α a (a + p₁.length) = p₁ := by
        rw [← biSlice_take α hb₁_le, hbp₂, ← ht, List.take_left]
      have hab₂_lt : a < b₂ := by
        have := congrArg List.length hbp₂; rw [biSlice_length] at this
        have := List.length_pos_iff.mpr (hBne p₂ hp₂); omega
      have h1 : isNewInterval X w α a (a + p₁.length) :=
        (hnew_iff _ _).mpr ⟨by have := List.length_pos_iff.mpr (hBne p₁ hp₁); omega, by rwa [hbp₁]⟩
      have h2 : isNewInterval X w α a b₂ := (hnew_iff _ _).mpr ⟨hab₂_lt, by rwa [hbp₂]⟩
      have heq := isNewInterval_unique_start hX hL h1 h2
      rw [← hbp₁, heq, hbp₂]
    · intro p₁ hp₁ p₂ hp₂ ⟨t, ht⟩
      obtain ⟨a₂, b, hab₂, hbp₂⟩ := exists_biSlice_of_mem hα (hBF hp₂)
      have ha₁_ge : a₂ ≤ b - p₁.length := by
        have := congrArg List.length ht; rw [← hbp₂, biSlice_length, List.length_append] at this; omega
      have hbp₁ : biSlice α (b - p₁.length) b = p₁ := by
        have hlen : ((t ++ p₁).length : ℤ) = b - a₂ := by
          have h1 : (t ++ p₁).length = (b - a₂).toNat := by rw [ht, ← hbp₂, biSlice_length]
          have h2 : a₂ ≤ b := by have := congrArg List.length ht; rw [← hbp₂, biSlice_length, List.length_append] at this; omega
          omega
        have hd := congrArg (List.drop t.length) (ht.trans hbp₂.symm)
        have hd_le : a₂ + ↑t.length ≤ b := by have := congrArg List.length ht; rw [← hbp₂, biSlice_length, List.length_append] at this; omega
        rw [List.drop_left, biSlice_drop α hd_le] at hd
        have : a₂ + t.length = b - p₁.length := by simp [List.length_append] at hlen; omega
        rw [this] at hd; exact hd.symm
      have hab₂_lt : a₂ < b := by
        have := congrArg List.length hbp₂; rw [biSlice_length] at this
        have := List.length_pos_iff.mpr (hBne p₂ hp₂); omega
      have h1 : isNewInterval X w α (b - p₁.length) b :=
        (hnew_iff _ _).mpr ⟨by have := List.length_pos_iff.mpr (hBne p₁ hp₁); omega, by rwa [hbp₁]⟩
      have h2 : isNewInterval X w α a₂ b := (hnew_iff _ _).mpr ⟨hab₂_lt, by rwa [hbp₂]⟩
      have heq := isNewInterval_unique_end hX hL h1 h2
      rw [← hbp₁, heq, hbp₂]
  have hBcov : HasCoverageAt F B L := by
    intro v hvF hvL
    obtain ⟨a, b, hab, hbv⟩ := exists_biSlice_of_mem hα hvF
    constructor
    · obtain ⟨b', hb'⟩ := isNewInterval_exists_start hXF hX hw hα hL hcov hdeg a
      have ⟨hlt', hmem'⟩ := (hnew_iff a b').mp hb'
      have hlen' : b' - a ≤ L := by
        obtain ⟨x, hxX, hinf⟩ := hfac _ hmem'
        have := le_trans hinf.length_le (hL x hxX)
        rw [biSlice_length] at this; omega
      refine ⟨biSlice α a b', hmem', ?_⟩
      have hble : b' ≤ b := by have := congrArg List.length hbv; rw [biSlice_length] at this; omega
      rw [← hbv]; exact biSlice_prefix α hlt'.le hble
    · obtain ⟨a', ha'⟩ := isNewInterval_exists_end hXF hX hw hα hL hcov hdeg b
      have ⟨hlt', hmem'⟩ := (hnew_iff a' b).mp ha'
      have hlen' : b - a' ≤ L := by
        obtain ⟨x, hxX, hinf⟩ := hfac _ hmem'
        have := le_trans hinf.length_le (hL x hxX)
        rw [biSlice_length] at this; omega
      refine ⟨biSlice α a' b, hmem', ?_⟩
      have hale : a ≤ a' := by have := congrArg List.length hbv; rw [biSlice_length] at this; omega
      rw [← hbv]; exact biSlice_suffix α hale hlt'.le
  have hBmax : IsMaximalBifixIn F B := maximal_of_hasCoverage hF ⟨hBF, hB_bifix⟩ hBcov
  -- Cell coverage of B equals cell coverage of X (hence degree d)!
  have hBdeg : HasDegree F B d := by
    have hBL : ∀ p ∈ B, p.length ≤ L := fun p hp => by
      obtain ⟨x, hxX, hinf⟩ := hfac p hp
      exact le_trans hinf.length_le (hL x hxX)
    have hcell_eq : (cellSet B α 0).ncard = (cellSet X α 0).ncard := by
      classical
      let NW : Set (ℤ × ℤ) := {p ∈ cellSet X α 0 | biSlice α p.1 p.2 ≠ w}
      let W : Set (ℤ × ℤ) := {p ∈ cellSet X α 0 | biSlice α p.1 p.2 = w}
      have hfin_X : (cellSet X α 0).Finite := cellSet_finite (α := α) hL 0
      have hfin_NW : NW.Finite := hfin_X.subset fun _ h => h.1
      have hfin_W : W.Finite := hfin_X.subset fun _ h => h.1
      have hfin_B : (cellSet B α 0).Finite := cellSet_finite (α := α) hBL 0
      have hdisj_X : Disjoint NW W := by
        rw [Set.disjoint_left]; rintro p h1 h2; exact h1.2 h2.2
      have hunion_X : NW ∪ W = cellSet X α 0 := by
        ext p; simp only [Set.mem_union, NW, W, Set.mem_ofPred_eq]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases heq : biSlice α p.1 p.2 = w; exact Or.inr ⟨h, heq⟩; exact Or.inl ⟨h, heq⟩
      have hX_split : (cellSet X α 0).ncard = NW.ncard + W.ncard := by
        rw [← hunion_X, Set.ncard_union_eq hdisj_X hfin_NW hfin_W]
      -- Helper: pieces belonging to a fixed enclosing interval `(h, l) ∈ NW`
      let piecesOf : ℤ × ℤ → Set (ℤ × ℤ) := fun p =>
        {q : ℤ × ℤ | q.1 ≤ 0 ∧ 0 < q.2 ∧
          ((q.1 = p.1 ∧ q.2 = p.2 ∧
              ¬ ∃ i j : ℤ, biSlice α i j = w ∧ isAssignedCopy X α p.1 p.2 i j) ∨
           (∃ i j : ℤ, biSlice α i j = w ∧ isAssignedCopy X α p.1 p.2 i j ∧
              q.1 = p.1 ∧ q.2 = j ∧
              ∀ i' j' : ℤ, biSlice α i' j' = w → isAssignedCopy X α p.1 p.2 i' j' → i ≤ i') ∨
           (∃ i j : ℤ, biSlice α i j = w ∧ isAssignedCopy X α p.1 p.2 i j ∧
              q.1 = i ∧ q.2 = p.2 ∧
              ∀ i' j' : ℤ, biSlice α i' j' = w → isAssignedCopy X α p.1 p.2 i' j' → i' ≤ i) ∨
           (∃ i₁ j₁ i₂ j₂ : ℤ,
              biSlice α i₁ j₁ = w ∧ isAssignedCopy X α p.1 p.2 i₁ j₁ ∧
              biSlice α i₂ j₂ = w ∧ isAssignedCopy X α p.1 p.2 i₂ j₂ ∧
              i₁ < i₂ ∧ q.1 = i₁ ∧ q.2 = j₂ ∧
              ∀ i' j' : ℤ, biSlice α i' j' = w → isAssignedCopy X α p.1 p.2 i' j' → i₁ < i' → i₂ ≤ i'))}
      let assignedTo : ℤ × ℤ → Set (ℤ × ℤ) := fun p =>
        {q ∈ W | isAssignedCopy X α p.1 p.2 q.1 q.2}
      have hcopy_disj : ∀ {h l i j : ℤ}, isAssignedCopy X α h l i j →
          biSlice α i j = w → biSlice α h l ≠ w := by
        intro h l i j hass hwi heq
        have h1 := congrArg List.length hwi; have h2 := congrArg List.length heq
        rw [biSlice_length] at h1 h2
        have := hass.1; have := hass.2.1; have := hass.2.2.1.1; omega
      have hhas_uniq_encl : ∀ {h₁ l₁ h₂ l₂ i j : ℤ},
          isInterval X α h₁ l₁ → isAssignedCopy X α h₁ l₁ i j →
          isInterval X α h₂ l₂ → isAssignedCopy X α h₂ l₂ i j →
          (h₁, l₁) = (h₂, l₂) := by
        intro h₁ l₁ h₂ l₂ i j he₁ ha₁ he₂ ha₂
        have hm1 := ((isAssignedCopy_iff_earliest hX hL he₁).mp ha₁).2.2.2
        have hm2 := ((isAssignedCopy_iff_earliest hX hL he₂).mp ha₂).2.2.2
        have hh : h₁ = h₂ := le_antisymm (hm1 h₂ l₂ he₂ ha₂.1 ha₂.2.1) (hm2 h₁ l₁ he₁ ha₁.1 ha₁.2.1)
        subst hh
        exact Prod.ext rfl (isInterval_unique_end hX.1 he₁ he₂)
      have hpieces_card : ∀ p ∈ NW, (piecesOf p).ncard = 1 + (assignedTo p).ncard := by
        rintro ⟨h, l⟩ ⟨⟨hh0, h0l, he⟩, hnew⟩
        let C : Set (ℤ × ℤ) := {q | biSlice α q.1 q.2 = w ∧ isAssignedCopy X α h l q.1 q.2}
        have hfin_C : C.Finite := assigned_copies_finite h l
        let allP : Set (ℤ × ℤ) := {q | q.1 < q.2 ∧
          ((q.1 = h ∧ q.2 = l ∧ ¬ ∃ i j : ℤ, biSlice α i j = w ∧ isAssignedCopy X α h l i j) ∨
           (∃ i j : ℤ, biSlice α i j = w ∧ isAssignedCopy X α h l i j ∧
              q.1 = h ∧ q.2 = j ∧ ∀ i' j' : ℤ, biSlice α i' j' = w → isAssignedCopy X α h l i' j' → i ≤ i') ∨
           (∃ i j : ℤ, biSlice α i j = w ∧ isAssignedCopy X α h l i j ∧
              q.1 = i ∧ q.2 = l ∧ ∀ i' j' : ℤ, biSlice α i' j' = w → isAssignedCopy X α h l i' j' → i' ≤ i) ∨
           (∃ i₁ j₁ i₂ j₂ : ℤ, biSlice α i₁ j₁ = w ∧ isAssignedCopy X α h l i₁ j₁ ∧
              biSlice α i₂ j₂ = w ∧ isAssignedCopy X α h l i₂ j₂ ∧
              i₁ < i₂ ∧ q.1 = i₁ ∧ q.2 = j₂ ∧
              ∀ i' j' : ℤ, biSlice α i' j' = w → isAssignedCopy X α h l i' j' → i₁ < i' → i₂ ≤ i'))}
        have hfin_allP : allP.Finite :=
          (Finset.finite_toSet (Finset.Icc h l ×ˢ Finset.Icc h l)).subset fun ⟨a, b⟩ ⟨hab, hp⟩ => by
            simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
            rcases hp with ⟨rfl, rfl, _⟩ | ⟨i, j, _, ha, rfl, rfl, _⟩ |
                ⟨i, j, _, ha, rfl, rfl, _⟩ | ⟨i₁, j₁, i₂, j₂, _, ha₁, _, ha₂, _, rfl, rfl, _⟩
            · exact ⟨⟨le_rfl, hab.le⟩, ⟨hab.le, le_rfl⟩⟩
            · have := ha.2.1; exact ⟨⟨le_rfl, by omega⟩, ⟨by omega, by omega⟩⟩
            · have := ha.1; exact ⟨⟨by omega, by omega⟩, ⟨by omega, le_rfl⟩⟩
            · have := ha₁.1; have := ha₂.2.1; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        let A_le : Set (ℤ × ℤ) := {q ∈ allP | q.1 ≤ 0}
        let B_le : Set (ℤ × ℤ) := {q ∈ allP | q.2 ≤ 0}
        have hsub_BA : B_le ⊆ A_le := fun q ⟨hq, hb⟩ => ⟨hq, by have := hq.1; omega⟩
        have hdiff_eq : A_le \ B_le = piecesOf (h, l) := by
          ext ⟨a, b⟩
          simp only [Set.mem_sdiff, A_le, B_le, allP, piecesOf, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨⟨⟨_, hp⟩, ha⟩, hnot⟩
            have hb : 0 < b := by by_contra hle; push Not at hle; exact hnot ⟨⟨by
              rcases hp with ⟨h1, h2, _⟩ | ⟨i, j, _, hass, h1, h2, _⟩ |
                  ⟨i, j, _, hass, h1, h2, _⟩ | ⟨i₁, j₁, i₂, j₂, _, ha₁, _, ha₂, _, h1, h2, _⟩
              · rw [h1, h2]; exact he.1
              · rw [h1, h2]; have := hass.1; have := hass.2.2.1.1; omega
              · rw [h1, h2]; have := hass.2.1; have := hass.2.2.1.1; omega
              · rw [h1, h2]; have := ha₂.2.2.1.1; omega, hp⟩, hle⟩
            exact ⟨ha, hb, hp⟩
          · rintro ⟨ha, hb, hp⟩
            exact ⟨⟨⟨by omega, hp⟩, ha⟩, fun ⟨_, hle⟩ => by omega⟩
        have hnew_of_p : ∀ {a b : ℤ}, (a, b) ∈ allP → isNewInterval X w α a b := by
          rintro a b ⟨_, hp⟩
          rcases hp with ⟨h1, h2, hno⟩ | ⟨i, j, hw', ha, h1, h2, hm⟩ |
              ⟨i, j, hw', ha, h1, h2, hm⟩ | ⟨i₁, j₁, i₂, j₂, hw₁, ha₁, hw₂, ha₂, hlt, h1, h2, hm⟩
          · dsimp only at h1 h2; rw [h1, h2]; exact Or.inl ⟨he, hnew, hno⟩
          · dsimp only at h1 h2; rw [h1, h2]; exact Or.inr (Or.inl ⟨l, i, j, he, hw', ha, rfl, hm⟩)
          · dsimp only at h1 h2; rw [h1, h2]; exact Or.inr (Or.inr (Or.inl ⟨h, i, j, he, hw', ha, rfl, hm⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨h, l, i₁, j₁, i₂, j₂, he, hw₁, ha₁, hw₂, ha₂, hlt, h1, h2, hm⟩))
        have hA_card : A_le.ncard = 1 + {q ∈ C | q.1 ≤ 0}.ncard := by
          let CL : Set (ℤ × ℤ) := {q ∈ C | q.1 ≤ 0}
          let L_le : Set ℤ := insert h (Prod.fst '' CL)
          have hfin_CL : CL.Finite := hfin_C.subset fun _ h' => h'.1
          have hnotmem : h ∉ Prod.fst '' CL := by
            rintro ⟨⟨i, j⟩, ⟨⟨_, hass⟩, _⟩, heq⟩; dsimp only at heq; exact lt_irrefl _ (heq ▸ hass.1)
          have hinj_CL : (Prod.fst '' CL).ncard = CL.ncard := by
            symm
            refine Set.ncard_congr (fun q _ => q.1) (fun q hq => ⟨q, hq, rfl⟩) ?_
              (fun _ ⟨q, hq, heq⟩ => ⟨q, hq, heq⟩)
            rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h1 h2 heq
            dsimp only at heq; subst heq
            exact Prod.ext rfl (isInterval_unique_end hX.1 h1.1.2.2.2.1 h2.1.2.2.2.1)
          have hL_card : L_le.ncard = 1 + CL.ncard := by
            rw [Set.ncard_insert_of_notMem hnotmem (hfin_CL.image Prod.fst), hinj_CL]; omega
          rw [← hL_card]
          refine Set.ncard_congr (fun q _ => q.1) ?_ ?_ ?_
          · rintro ⟨a, b⟩ ⟨⟨_, hp⟩, ha⟩
            rcases hp with ⟨h1, _, _⟩ | ⟨_, _, _, _, h1, _, _⟩ |
                ⟨i, j, hwi, hass, h1, _, _⟩ | ⟨i₁, j₁, _, _, hwi₁, ha₁, _, _, _, h1, _, _⟩
            · rw [h1]; exact Set.mem_insert _ _
            · rw [h1]; exact Set.mem_insert _ _
            · rw [h1]; exact Set.mem_insert_of_mem _ ⟨(i, j), ⟨⟨hwi, hass⟩, h1 ▸ ha⟩, rfl⟩
            · rw [h1]; exact Set.mem_insert_of_mem _ ⟨(i₁, j₁), ⟨⟨hwi₁, ha₁⟩, h1 ▸ ha⟩, rfl⟩
          · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h1 h2 haeq
            dsimp only at haeq; subst haeq
            exact Prod.ext rfl (isNewInterval_unique_start hX hL (hnew_of_p h1.1) (hnew_of_p h2.1))
          · intro a ha
            rcases ha with ha_eq | ⟨⟨i, j⟩, ⟨⟨hwi, hass⟩, hi0⟩, ha_eq⟩
            · by_cases hne : C.Nonempty
              · let S := hfin_C.toFinset
                obtain ⟨⟨i₁, j₁⟩, hmS, hfst⟩ :=
                  Finset.mem_image.mp (Finset.min'_mem (S.image Prod.fst) ((hfin_C.toFinset_nonempty.mpr hne).image _))
                have hm := hfin_C.mem_toFinset.mp hmS
                refine ⟨(h, j₁), ⟨⟨by have := hm.2.1; have := hm.2.2.2.1.1; omega,
                  Or.inr (Or.inl ⟨i₁, j₁, hm.1, hm.2, rfl, rfl, fun i' j' hw' ha' => by
                    dsimp only at hfst; rw [hfst]
                    exact Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst
                      (hfin_C.mem_toFinset.mpr (show (i', j') ∈ C from ⟨hw', ha'⟩)))⟩)⟩, hh0⟩, ha_eq.symm⟩
              · exact ⟨(h, l), ⟨⟨he.1, Or.inl ⟨rfl, rfl, fun ⟨i, j, hw', ha'⟩ => hne ⟨(i, j), hw', ha'⟩⟩⟩, hh0⟩, ha_eq.symm⟩
            · let nexts := {q ∈ C | i < q.1}
              have hfin_n : nexts.Finite := hfin_C.subset fun _ h' => h'.1
              by_cases hne : nexts.Nonempty
              · let S := hfin_n.toFinset
                obtain ⟨⟨i₂, j₂⟩, hmS, hfst⟩ :=
                  Finset.mem_image.mp (Finset.min'_mem (S.image Prod.fst) ((hfin_n.toFinset_nonempty.mpr hne).image _))
                have hm := hfin_n.mem_toFinset.mp hmS
                refine ⟨(i, j₂), ⟨⟨by have := hm.1.2.2.2.1.1; have := hm.2; omega,
                  Or.inr (Or.inr (Or.inr ⟨i, j, i₂, j₂, hwi, hass, hm.1.1, hm.1.2, hm.2, rfl, rfl,
                    fun i' j' hw' ha' hlt' => by
                      dsimp only at hfst; rw [hfst]
                      exact Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst
                        (hfin_n.mem_toFinset.mpr (show (i', j') ∈ nexts from ⟨⟨hw', ha'⟩, hlt'⟩)))⟩))⟩, hi0⟩, ha_eq⟩
              · exact ⟨(i, l), ⟨⟨by have := hass.2.1; have := hass.2.2.1.1; omega,
                  Or.inr (Or.inr (Or.inl ⟨i, j, hwi, hass, rfl, rfl, fun i' j' hw' ha' => by
                    by_contra hgt; push Not at hgt; exact hne ⟨(i', j'), ⟨hw', ha'⟩, hgt⟩⟩))⟩, hi0⟩, ha_eq⟩
        have hB_card : B_le.ncard = {q ∈ C | q.2 ≤ 0}.ncard := by
          let CR : Set (ℤ × ℤ) := {q ∈ C | q.2 ≤ 0}
          have hR_card : (Prod.snd '' CR).ncard = CR.ncard := by
            symm
            refine Set.ncard_congr (fun q _ => q.2) (fun q hq => ⟨q, hq, rfl⟩) ?_
              (fun _ ⟨q, hq, heq⟩ => ⟨q, hq, heq⟩)
            rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h1 h2 heq
            dsimp only at heq; subst heq
            exact Prod.ext (isInterval_unique_start hX.2 h1.1.2.2.2.1 h2.1.2.2.2.1) rfl
          rw [← hR_card]
          refine Set.ncard_congr (fun q _ => q.2) ?_ ?_ ?_
          · rintro ⟨a, b⟩ ⟨⟨_, hp⟩, hb⟩
            rcases hp with ⟨_, h2, _⟩ | ⟨i, j, hwi, hass, _, h2, _⟩ |
                ⟨_, _, _, _, _, h2, _⟩ | ⟨_, _, i₂, j₂, _, _, hwi₂, ha₂, _, _, h2, _⟩
            · rw [h2] at hb; omega
            · exact ⟨(i, j), ⟨⟨hwi, hass⟩, h2 ▸ hb⟩, h2.symm⟩
            · rw [h2] at hb; omega
            · exact ⟨(i₂, j₂), ⟨⟨hwi₂, ha₂⟩, h2 ▸ hb⟩, h2.symm⟩
          · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h1 h2 hbeq
            dsimp only at hbeq; subst hbeq
            exact Prod.ext (isNewInterval_unique_end hX hL (hnew_of_p h1.1) (hnew_of_p h2.1)) rfl
          · rintro b ⟨⟨i, j⟩, ⟨⟨hwi, hass⟩, hj0⟩, rfl⟩
            let prevs := {q ∈ C | q.1 < i}
            have hfin_p : prevs.Finite := hfin_C.subset fun _ h' => h'.1
            by_cases hne : prevs.Nonempty
            · let S := hfin_p.toFinset
              obtain ⟨⟨i₁, j₁⟩, hmS, hfst⟩ :=
                Finset.mem_image.mp (Finset.max'_mem (S.image Prod.fst) ((hfin_p.toFinset_nonempty.mpr hne).image _))
              have hm := hfin_p.mem_toFinset.mp hmS
              refine ⟨(i₁, j), ⟨⟨by have := hass.2.2.1.1; have := hm.2; omega,
                Or.inr (Or.inr (Or.inr ⟨i₁, j₁, i, j, hm.1.1, hm.1.2, hwi, hass, hm.2, rfl, rfl,
                  fun i' j' hw' ha' hlt' => by
                    by_contra hlt_i; push Not at hlt_i
                    have hle : i' ≤ i₁ := by
                      dsimp only at hfst; rw [hfst]
                      exact Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.fst
                        (hfin_p.mem_toFinset.mpr (show (i', j') ∈ prevs from ⟨⟨hw', ha'⟩, hlt_i⟩)))
                    omega⟩))⟩, hj0⟩, rfl⟩
            · exact ⟨(h, j), ⟨⟨by have := hass.1; have := hass.2.2.1.1; omega,
                Or.inr (Or.inl ⟨i, j, hwi, hass, rfl, rfl, fun i' j' hw' ha' => by
                  by_contra hlt; push Not at hlt; exact hne ⟨(i', j'), ⟨hw', ha'⟩, hlt⟩⟩)⟩, hj0⟩, rfl⟩
        have hC_split : {q ∈ C | q.1 ≤ 0}.ncard = {q ∈ C | q.2 ≤ 0}.ncard + (assignedTo (h, l)).ncard := by
          have hdisj : Disjoint {q ∈ C | q.2 ≤ 0} (assignedTo (h, l)) := by
            rw [Set.disjoint_left]; rintro q h1 h2; have := h1.2; have := h2.1.1.2.1; omega
          have hunion : {q ∈ C | q.2 ≤ 0} ∪ assignedTo (h, l) = {q ∈ C | q.1 ≤ 0} := by
            ext ⟨i, j⟩
            simp only [Set.mem_union, assignedTo, W, cellSet, Set.mem_ofPred_eq]
            constructor
            · rintro (⟨hC, hj⟩ | ⟨⟨⟨hi0, h0j, hij⟩, hwi⟩, hass⟩)
              · exact ⟨hC, by have := hC.2.2.2.1.1; omega⟩
              · exact ⟨⟨hwi, hass⟩, hi0⟩
            · rintro ⟨⟨hwi, hass⟩, hi0⟩
              by_cases hj : j ≤ 0
              · exact Or.inl ⟨⟨hwi, hass⟩, hj⟩
              · exact Or.inr ⟨⟨⟨hi0, by omega, hass.2.2.1⟩, hwi⟩, hass⟩
          rw [← hunion, Set.ncard_union_eq hdisj (hfin_C.subset fun _ h => h.1)
            (hfin_W.subset fun _ h => h.1)]
        have hdiff_card := Set.ncard_sdiff hsub_BA (hfin_allP.subset fun _ h => h.1)
        rw [hdiff_eq] at hdiff_card
        omega
      -- Partition `cellSet B α 0` by `NW` and `W` by `NW`
      have hB_part : cellSet B α 0 = ⋃ p ∈ hfin_NW.toFinset, piecesOf p := by
        ext ⟨a, b⟩
        simp only [cellSet, Set.mem_ofPred_eq, Set.mem_iUnion, hfin_NW.mem_toFinset]
        constructor
        · rintro ⟨ha0, h0b, hab, hmemB⟩
          have hn := (hnew_iff a b).mpr ⟨hab, hmemB⟩
          rcases hn with ⟨hi, hne, hno⟩ | ⟨l, i, j, he, hw', ha, hb_eq, hm⟩ |
              ⟨h, i, j, he, hw', ha, ha_eq, hm⟩ |
              ⟨h, l, i₁, j₁, i₂, j₂, he, hw₁, ha₁, hw₂, ha₂, hlt, ha_eq, hb_eq, hm⟩
          · exact ⟨(a, b), ⟨⟨ha0, h0b, hi⟩, hne⟩, ha0, h0b, Or.inl ⟨rfl, rfl, hno⟩⟩
          · exact ⟨(a, l), ⟨⟨ha0, by have := ha.2.1; omega, he⟩, hcopy_disj ha hw'⟩,
              ha0, h0b, Or.inr (Or.inl ⟨i, j, hw', ha, rfl, hb_eq, hm⟩)⟩
          · exact ⟨(h, b), ⟨⟨by have := ha.1; omega, h0b, he⟩, hcopy_disj ha hw'⟩,
              ha0, h0b, Or.inr (Or.inr (Or.inl ⟨i, j, hw', ha, ha_eq, rfl, hm⟩))⟩
          · exact ⟨(h, l), ⟨⟨by have := ha₁.1; omega, by have := ha₂.2.1; omega, he⟩, hcopy_disj ha₁ hw₁⟩,
              ha0, h0b, Or.inr (Or.inr (Or.inr ⟨i₁, j₁, i₂, j₂, hw₁, ha₁, hw₂, ha₂, hlt, ha_eq, hb_eq, hm⟩))⟩
        · rintro ⟨⟨h, l⟩, ⟨⟨_, _, he⟩, hnew⟩, ha0, h0b, hp⟩
          have hn : isNewInterval X w α a b := by
            rcases hp with ⟨h1, h2, hno⟩ | ⟨i, j, hw', ha, h1, h2, hm⟩ |
                ⟨i, j, hw', ha, h1, h2, hm⟩ | ⟨i₁, j₁, i₂, j₂, hw₁, ha₁, hw₂, ha₂, hlt, h1, h2, hm⟩
            · dsimp only at h1 h2; rw [h1, h2]; exact Or.inl ⟨he, hnew, hno⟩
            · dsimp only at h1 h2; rw [h1, h2]; exact Or.inr (Or.inl ⟨l, i, j, he, hw', ha, rfl, hm⟩)
            · dsimp only at h1 h2; rw [h1, h2]; exact Or.inr (Or.inr (Or.inl ⟨h, i, j, he, hw', ha, rfl, hm⟩))
            · dsimp only at h1 h2; rw [h1, h2]; exact Or.inr (Or.inr (Or.inr ⟨h, l, i₁, j₁, i₂, j₂, he, hw₁, ha₁, hw₂, ha₂, hlt, rfl, rfl, hm⟩))
          have ⟨hlt, hmemB⟩ := (hnew_iff a b).mp hn
          exact ⟨ha0, h0b, hlt, hmemB⟩
      have hB_disj : (hfin_NW.toFinset : Set (ℤ × ℤ)).PairwiseDisjoint piecesOf := by
        rintro ⟨h₁, l₁⟩ hm₁ ⟨h₂, l₂⟩ hm₂ hne
        change Disjoint (piecesOf (h₁, l₁)) (piecesOf (h₂, l₂))
        rw [Set.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        have hp1 := hfin_NW.mem_toFinset.mp hm₁
        have hp2 := hfin_NW.mem_toFinset.mp hm₂
        have hno_eq : ∀ {h l i j : ℤ}, isInterval X α h l → isAssignedCopy X α h l i j →
            biSlice α i j = w → biSlice α h l ≠ w →
            (h ≠ i) ∧ (l ≠ j) := fun _ hass hw' hne =>
          ⟨ne_of_lt hass.1, ne_of_gt hass.2.1⟩
        have hbad_pref : ∀ {h₁ l₁ h₂ l₂ i j : ℤ}, isInterval X α h₁ l₁ → biSlice α h₁ l₁ ≠ w →
            isInterval X α h₂ l₂ → isAssignedCopy X α h₂ l₂ i j → biSlice α i j = w →
            h₁ = i → False := by
          intro h₁ l₁ h₂ l₂ i j he₁ hne₁ _ ha₂ hw₂ heq
          have he₁' : isInterval X α i l₁ := heq ▸ he₁
          have hle : l₁ = j := isInterval_unique_end hX.1 he₁' ha₂.2.2.1
          exact hne₁ (by rw [heq, hle]; exact hw₂)
        have hbad_suf : ∀ {h₁ l₁ h₂ l₂ i j : ℤ}, isInterval X α h₁ l₁ → biSlice α h₁ l₁ ≠ w →
            isInterval X α h₂ l₂ → isAssignedCopy X α h₂ l₂ i j → biSlice α i j = w →
            l₁ = j → False := by
          intro h₁ l₁ h₂ l₂ i j he₁ hne₁ _ ha₂ hw₂ heq
          have he₁' : isInterval X α h₁ j := heq ▸ he₁
          have hhe : h₁ = i := isInterval_unique_start hX.2 he₁' ha₂.2.2.1
          exact hne₁ (by rw [hhe, heq]; exact hw₂)
        rcases h1.2.2 with ⟨ha1, hb1, hno₁⟩ | ⟨i, j, hw₁, ha₁, ha1, hb1, _⟩ |
            ⟨i, j, hw₁, ha₁, ha1, hb1, _⟩ | ⟨i₁, j₁, i₂, j₂, hw₁, ha₁, _, _, _, ha1, hb1, _⟩ <;>
        rcases h2.2.2 with ⟨ha2, hb2, hno₂⟩ | ⟨i', j', hw₂, ha₂, ha2, hb2, _⟩ |
            ⟨i', j', hw₂, ha₂, ha2, hb2, _⟩ | ⟨i₁', j₁', i₂', j₂', hw₂, ha₂, _, _, _, ha2, hb2, _⟩ <;>
        dsimp only at ha1 hb1 ha2 hb2
        · exact hne (Prod.ext (ha1.symm.trans ha2) (hb1.symm.trans hb2))
        · exact hbad_suf hp1.1.2.2 hp1.2 hp2.1.2.2 ha₂ hw₂ (hb1.symm.trans hb2)
        · exact hbad_pref hp1.1.2.2 hp1.2 hp2.1.2.2 ha₂ hw₂ (ha1.symm.trans ha2)
        · exact hbad_pref hp1.1.2.2 hp1.2 hp2.1.2.2 ha₂ hw₂ (ha1.symm.trans ha2)
        · exact hbad_suf hp2.1.2.2 hp2.2 hp1.1.2.2 ha₁ hw₁ (hb2.symm.trans hb1)
        · have hj_e : j = j' := hb1.symm.trans hb2
          have hi_e : i = i' := isInterval_unique_start hX.2 (hj_e ▸ ha₁.2.2.1) ha₂.2.2.1
          exact hne (hhas_uniq_encl hp1.1.2.2 (hi_e ▸ hj_e ▸ ha₁) hp2.1.2.2 ha₂)
        · exact hbad_pref hp1.1.2.2 hp1.2 hp2.1.2.2 ha₂ hw₂ (ha1.symm.trans ha2)
        · exact hbad_pref hp1.1.2.2 hp1.2 hp2.1.2.2 ha₂ hw₂ (ha1.symm.trans ha2)
        · exact hbad_pref hp2.1.2.2 hp2.2 hp1.1.2.2 ha₁ hw₁ (ha2.symm.trans ha1)
        · exact hbad_pref hp2.1.2.2 hp2.2 hp1.1.2.2 ha₁ hw₁ (ha2.symm.trans ha1)
        · have hi_e : i = i' := ha1.symm.trans ha2
          have hj_e : j = j' := isInterval_unique_end hX.1 (hi_e ▸ ha₁.2.2.1) ha₂.2.2.1
          exact hne (hhas_uniq_encl hp1.1.2.2 (hi_e ▸ hj_e ▸ ha₁) hp2.1.2.2 ha₂)
        · have hi_e : i = i₁' := ha1.symm.trans ha2
          have hj_e : j = j₁' := isInterval_unique_end hX.1 (hi_e ▸ ha₁.2.2.1) ha₂.2.2.1
          exact hne (hhas_uniq_encl hp1.1.2.2 (hi_e ▸ hj_e ▸ ha₁) hp2.1.2.2 ha₂)
        · exact hbad_pref hp2.1.2.2 hp2.2 hp1.1.2.2 ha₁ hw₁ (ha2.symm.trans ha1)
        · exact hbad_pref hp2.1.2.2 hp2.2 hp1.1.2.2 ha₁ hw₁ (ha2.symm.trans ha1)
        · have hi_e : i₁ = i' := ha1.symm.trans ha2
          have hj_e : j₁ = j' := isInterval_unique_end hX.1 (hi_e ▸ ha₁.2.2.1) ha₂.2.2.1
          exact hne (hhas_uniq_encl hp1.1.2.2 (hi_e ▸ hj_e ▸ ha₁) hp2.1.2.2 ha₂)
        · have hi_e : i₁ = i₁' := ha1.symm.trans ha2
          have hj_e : j₁ = j₁' := isInterval_unique_end hX.1 (hi_e ▸ ha₁.2.2.1) ha₂.2.2.1
          exact hne (hhas_uniq_encl hp1.1.2.2 (hi_e ▸ hj_e ▸ ha₁) hp2.1.2.2 ha₂)
      have hW_part : W = ⋃ p ∈ hfin_NW.toFinset, assignedTo p := by
        ext ⟨i, j⟩
        simp only [Set.mem_iUnion, hfin_NW.mem_toFinset, assignedTo]
        constructor
        · intro hq
          have hpos : 0 < enclCount X α i j := by
            have h1 := enclCount_add_parseCount_eq_degree hX hα hL hcov hdeg hq.1.2.2.1.le
            have h2 := parseCount_internal_lt_degree hXF hX hα hL hcov hdeg hw.1
            have heq_w : biSlice α i j = w := hq.2; change enclCount X α i j + parseCount X (biSlice α i j) = d at h1; rw [heq_w] at h1; omega
          obtain ⟨⟨h, l⟩, ⟨he, hass⟩, _⟩ := exists_unique_assigned_enclosure hX hL hq.1.2.2 hpos
          exact ⟨(h, l), ⟨⟨by have := hass.1; have := hq.1.1; omega,
            by have := hass.2.1; have := hq.1.2.1; omega, he⟩, hcopy_disj hass hq.2⟩, hq, hass⟩
        · rintro ⟨_, _, hq, _⟩; exact hq
      have hW_disj : (hfin_NW.toFinset : Set (ℤ × ℤ)).PairwiseDisjoint assignedTo := by
        intro p₁ hm₁ p₂ hm₂ hne
        change Disjoint (assignedTo p₁) (assignedTo p₂)
        rw [Set.disjoint_left]
        rintro ⟨i, j⟩ h1 h2
        exact hne (hhas_uniq_encl (hfin_NW.mem_toFinset.mp hm₁).1.2.2 h1.2
          (hfin_NW.mem_toFinset.mp hm₂).1.2.2 h2.2)
      have hncard_biUnion : ∀ (S : Finset (ℤ × ℤ)) (f : ℤ × ℤ → Set (ℤ × ℤ)),
          (∀ p ∈ S, (f p).Finite) → (S : Set (ℤ × ℤ)).PairwiseDisjoint f →
          (⋃ p ∈ S, f p).ncard = ∑ p ∈ S, (f p).ncard := by
        intro S f hfin hd
        induction S using Finset.induction_on with
        | empty => simp
        | @insert p s hps ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert hps]
          have hdisj_ps : Disjoint (f p) (⋃ q ∈ s, f q) := by
            rw [Set.disjoint_iUnion₂_right]
            intro q hq
            exact hd (Finset.mem_insert_self p s) (Finset.mem_insert_of_mem hq) (fun h => hps (h ▸ hq))
          have hfin_s : (⋃ q ∈ s, f q).Finite := by
            have hfin_bi : ∀ (T : Finset (ℤ × ℤ)), (∀ q ∈ T, (f q).Finite) → (⋃ q ∈ T, f q).Finite := by
              intro T hT; induction T using Finset.induction_on with
              | empty => simp
              | @insert q t _ iht =>
                rw [Finset.set_biUnion_insert]
                exact (hT q (Finset.mem_insert_self _ _)).union (iht fun r hr => hT r (Finset.mem_insert_of_mem hr))
            exact hfin_bi s fun q hq => hfin q (Finset.mem_insert_of_mem hq)
          rw [Set.ncard_union_eq hdisj_ps (hfin p (Finset.mem_insert_self p s)) hfin_s,
            ih (fun q hq => hfin q (Finset.mem_insert_of_mem hq))
              (hd.subset (by intro x hx; exact Finset.mem_insert_of_mem hx))]
      have hB_sum : (cellSet B α 0).ncard = ∑ p ∈ hfin_NW.toFinset, (piecesOf p).ncard := by
        rw [hB_part]
        exact hncard_biUnion hfin_NW.toFinset piecesOf
          (fun p hp => hfin_B.subset fun q hq => by
            rw [hB_part]; exact Set.mem_biUnion hp hq)
          hB_disj
      have hW_sum : W.ncard = ∑ p ∈ hfin_NW.toFinset, (assignedTo p).ncard := by
        rw [hW_part]
        exact hncard_biUnion hfin_NW.toFinset assignedTo
          (fun p _ => hfin_W.subset fun _ h => h.1)
          hW_disj
      rw [hB_sum, hX_split, hW_sum,
        show ∑ p ∈ hfin_NW.toFinset, (piecesOf p).ncard =
          ∑ p ∈ hfin_NW.toFinset, (1 + (assignedTo p).ncard) from
          Finset.sum_congr rfl fun p hp => hpieces_card p (hfin_NW.mem_toFinset.mp hp),
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_id,
        ← Set.ncard_coe_finset, hfin_NW.coe_toFinset]
    have hcX := cellCoverage_eq_degree hX hα hL hcov
    have hcB := cellCoverage_eq_degree hB_bifix hα hBL hBcov
    have hd_eq : (cellSet X α 0).ncard = d := by
      obtain ⟨v₁, hv₁, hf₁⟩ := hcX.2; obtain ⟨v₂, hv₂, hf₂⟩ := hdeg.2
      have := hdeg.1 v₁ hv₁; have := hcX.1 v₂ hv₂; omega
    rwa [hcell_eq, hd_eq] at hcB
  -- Helper: classify first, middle, last, and retained pieces of `B`!
  have hcopy_ne_w : ∀ {h l i j : ℤ}, isAssignedCopy X α h l i j →
      biSlice α i j = w → biSlice α h l ≠ w := by
    intro h l i j hass hwi heq
    have h1 := congrArg List.length hwi; have h2 := congrArg List.length heq
    rw [biSlice_length] at h1 h2
    have := hass.1; have := hass.2.1; have := hass.2.2.1.1; omega
  have hw_pos : 0 < w.length := List.length_pos_iff.mpr (hX.1.1 w hw.1.1)
  have hno_w_pref : ∀ {h l i j : ℤ}, isInterval X α h l → isAssignedCopy X α h l i j →
      biSlice α i j = w → biSlice α h (h + w.length) ≠ w := by
    intro h l i j he hass hwi heq
    have hpref : biSlice α h (h + w.length) <+: biSlice α h l :=
      biSlice_prefix α (by omega) (by have := hass.1; have := hass.2.1; have := assigned_end_eq_add hass.2.2.1.1.le hwi; omega)
    have hlen := congrArg List.length (hX.1.2 _ (by rw [heq]; exact hw.1.1) _ he.2 hpref)
    rw [biSlice_length, biSlice_length] at hlen
    have := hass.1; have := hass.2.1; have := assigned_end_eq_add hass.2.2.1.1.le hwi; omega
  have hno_w_suf : ∀ {h l i j : ℤ}, isInterval X α h l → isAssignedCopy X α h l i j →
      biSlice α i j = w → biSlice α (l - w.length) l ≠ w := by
    intro h l i j he hass hwi heq
    have hsuf : biSlice α (l - w.length) l <:+ biSlice α h l :=
      biSlice_suffix α (by have := hass.1; have := hass.2.1; have := assigned_end_eq_add hass.2.2.1.1.le hwi; omega) (by omega)
    have hlen := congrArg List.length (hX.2.2 _ (by rw [heq]; exact hw.1.1) _ he.2 hsuf)
    rw [biSlice_length, biSlice_length] at hlen
    have := hass.1; have := hass.2.1; have := assigned_end_eq_add hass.2.2.1.1.le hwi; omega
  have hnot_ret_ends_w : ∀ {h l : ℤ}, isInterval X α h l → biSlice α h l ≠ w →
      ¬ (w <:+ biSlice α h l) ∧ ¬ (w <+: biSlice α h l) := by
    intro h l he hne
    exact ⟨fun hs => hne (hX.2.2 _ hw.1.1 _ he.2 hs).symm,
      fun hp => hne (hX.1.2 _ hw.1.1 _ he.2 hp).symm⟩
  -- Piece classifications for `G₁`, `D₀`, `D₁`:
  have hB_end_w : ∀ {a b : ℤ}, isNewInterval X w α a b → w <:+ biSlice α a b →
      (∃ l i j : ℤ, isInterval X α a l ∧ biSlice α i j = w ∧ isAssignedCopy X α a l i j ∧
        b = j ∧ ∀ i' j' : ℤ, biSlice α i' j' = w → isAssignedCopy X α a l i' j' → i ≤ i') ∨
      (∃ h₀ l₀ i₁ j₁ i₂ j₂ : ℤ, isInterval X α h₀ l₀ ∧
        biSlice α i₁ j₁ = w ∧ isAssignedCopy X α h₀ l₀ i₁ j₁ ∧
        biSlice α i₂ j₂ = w ∧ isAssignedCopy X α h₀ l₀ i₂ j₂ ∧
        i₁ < i₂ ∧ a = i₁ ∧ b = j₂ ∧
        ∀ i' j' : ℤ, biSlice α i' j' = w → isAssignedCopy X α h₀ l₀ i' j' → i₁ < i' → i₂ ≤ i') := by
    intro a b hn hsuf
    rcases hn with ⟨hi, hne, _⟩ | h2 | ⟨h₀, i, j, he, hwi, hass, ha_eq, _⟩ | h4
    · exact absurd hsuf (hnot_ret_ends_w hi hne).1
    · exact Or.inl h2
    · exfalso
      rw [ha_eq] at hsuf
      have hlen : w.length ≤ (biSlice α i b).length := hsuf.length_le
      have : biSlice α (b - w.length) b = w := by
        have h1 := (isSuffix_iff_slice.mp hsuf).2
        have hlen' : w.length ≤ (b - i).toNat := by rwa [← biSlice_length α]
        have hi_lt_b : i < b := by omega
        rw [biSlice_length] at h1
        rw [biSlice_drop α (by omega)] at h1
        convert h1 using 2; omega
      exact hno_w_suf he hass hwi this
    · exact Or.inr h4
  have hB_start_w : ∀ {a b : ℤ}, isNewInterval X w α a b → w <+: biSlice α a b →
      (∃ h₀ i j : ℤ, isInterval X α h₀ b ∧ biSlice α i j = w ∧ isAssignedCopy X α h₀ b i j ∧
        a = i ∧ ∀ i' j' : ℤ, biSlice α i' j' = w → isAssignedCopy X α h₀ b i' j' → i' ≤ i) ∨
      (∃ h₀ l₀ i₁ j₁ i₂ j₂ : ℤ, isInterval X α h₀ l₀ ∧
        biSlice α i₁ j₁ = w ∧ isAssignedCopy X α h₀ l₀ i₁ j₁ ∧
        biSlice α i₂ j₂ = w ∧ isAssignedCopy X α h₀ l₀ i₂ j₂ ∧
        i₁ < i₂ ∧ a = i₁ ∧ b = j₂ ∧
        ∀ i' j' : ℤ, biSlice α i' j' = w → isAssignedCopy X α h₀ l₀ i' j' → i₁ < i' → i₂ ≤ i') := by
    intro a b hn hpref
    rcases hn with ⟨hi, hne, _⟩ | ⟨l₀, i, j, he, hwi, hass, hb_eq, _⟩ | h3 | h4
    · exact absurd hpref (hnot_ret_ends_w hi hne).2
    · exfalso
      rw [hb_eq] at hpref
      have hlen : w.length ≤ (biSlice α a j).length := hpref.length_le
      have : biSlice α a (a + w.length) = w := by
        have h1 := (isPrefix_iff_slice.mp hpref).2
        rwa [biSlice_take α (by rw [biSlice_length] at hlen; omega)] at h1
      exact hno_w_pref he hass hwi this
    · exact Or.inl h3
    · exact Or.inr h4
  have hproper : IsProperInternal B w := by
    obtain ⟨_, x, hxX, hstrict⟩ := hw.1
    obtain ⟨p, s, hp, hs, hps⟩ := hstrict
    obtain ⟨h, l, hhl, hxl⟩ := exists_biSlice_of_mem hα (hXF hxX)
    have hpp : 0 < p.length := List.length_pos_iff.mpr hp
    have hsp : 0 < s.length := List.length_pos_iff.mpr hs
    have hlen : p.length + w.length + s.length = (l - h).toNat := by
      rw [← biSlice_length α, hxl, ← hps]; simp [List.length_append]; omega
    have hwi : biSlice α (h + p.length) (h + p.length + w.length) = w := by
      have : slice (biSlice α h l) p.length (p.length + w.length) = w := by
        rw [hxl, ← hps]; exact slice_of_append p w s
      rw [biSlice_slice α (by omega)] at this
      convert this using 2; omega
    have hij : isInterval X α (h + p.length) (h + p.length + w.length) :=
      ⟨by omega, by rw [hwi]; exact hw.1.1⟩
    have hpos : 0 < enclCount X α (h + p.length) (h + p.length + w.length) :=
      (Set.ncard_pos (enclosures_finite_of_le (α := α) hL hij.1.le)).mpr
        ⟨(h, l), by omega, by omega, ⟨by omega, by rwa [hxl]⟩⟩
    obtain ⟨⟨h₀, l₀⟩, ⟨he₀, hass₀⟩, _⟩ := exists_unique_assigned_enclosure hX hL hij hpos
    have hfin_c := assigned_copies_finite (X := X) (w := w) (α := α) h₀ l₀
    have hne_c : {q : ℤ × ℤ | biSlice α q.1 q.2 = w ∧ isAssignedCopy X α h₀ l₀ q.1 q.2}.Nonempty :=
      ⟨(h + p.length, h + p.length + w.length), hwi, hass₀⟩
    obtain ⟨⟨i₁, j₁⟩, hm₁, hfst₁⟩ :=
      Finset.mem_image.mp (Finset.min'_mem (hfin_c.toFinset.image Prod.fst) ((hfin_c.toFinset_nonempty.mpr hne_c).image _))
    have hc₁ := hfin_c.mem_toFinset.mp hm₁
    have hfirst : isNewInterval X w α h₀ j₁ :=
      Or.inr (Or.inl ⟨l₀, i₁, j₁, he₀, hc₁.1, hc₁.2, rfl, fun i' j' hw' ha' => by
        dsimp only at hfst₁; rw [hfst₁]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst
          (hfin_c.mem_toFinset.mpr (show (i', j') ∈ _ from ⟨hw', ha'⟩)))⟩)
    obtain ⟨⟨i₂, j₂⟩, hm₂, hfst₂⟩ :=
      Finset.mem_image.mp (Finset.max'_mem (hfin_c.toFinset.image Prod.fst) ((hfin_c.toFinset_nonempty.mpr hne_c).image _))
    have hc₂ := hfin_c.mem_toFinset.mp hm₂
    have hlast : isNewInterval X w α i₂ l₀ :=
      Or.inr (Or.inr (Or.inl ⟨h₀, i₂, j₂, he₀, hc₂.1, hc₂.2, rfl, fun i' j' hw' ha' => by
        dsimp only at hfst₂; rw [hfst₂]
        exact Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.fst
          (hfin_c.mem_toFinset.mpr (show (i', j') ∈ _ from ⟨hw', ha'⟩)))⟩))
    refine ⟨hX.1.1 w hw.1.1, ?_, ?_⟩
    · refine ⟨biSlice α i₂ l₀, ((hnew_iff i₂ l₀).mp hlast).2, ?_, ?_⟩
      · rw [← hc₂.1]; exact biSlice_prefix α hc₂.2.2.2.1.1.le hc₂.2.2.1.le
      · intro heq; have h1 := congrArg List.length heq; have h2 := congrArg List.length hc₂.1
        rw [biSlice_length] at h2; rw [biSlice_length] at h1; have := hc₂.2.1; have := hc₂.2.2.1; have := hc₂.2.2.2.1.1; omega
    · refine ⟨biSlice α h₀ j₁, ((hnew_iff h₀ j₁).mp hfirst).2, ?_, ?_⟩
      · rw [← hc₁.1]; exact biSlice_suffix α hc₁.2.1.le hc₁.2.2.2.1.1.le
      · intro heq; have h1 := congrArg List.length heq; have h2 := congrArg List.length hc₁.1
        rw [biSlice_length] at h2; rw [biSlice_length] at h1; have := hc₁.2.1; omega
  have hw_not_B : w ∉ B := by
    intro hwB
    obtain ⟨u, huB, hwu, hne⟩ := hproper.2.1
    exact hne (hB_bifix.1.2 w hwB u huB hwu)
  have hQ0_comm : ∀ {L : List (List A)}, (∀ m ∈ L, m ∈ rightQ0 B w) →
      ∃ g' : List A, w ++ L.flatten = g' ++ w ∧ g'.length = L.flatten.length := by
    intro L
    induction L with
    | nil => intro _; exact ⟨[], by simp, by simp⟩
    | cons m ms ih =>
      intro hL
      obtain ⟨g, _, hgm⟩ := hL m (by simp)
      obtain ⟨g', hgs, hgl⟩ := ih (fun x hx => hL x (by simp [hx]))
      refine ⟨g ++ g', ?_, ?_⟩
      · calc w ++ (m :: ms).flatten = (w ++ m) ++ ms.flatten := by simp [List.append_assoc]
          _ = (g ++ w) ++ ms.flatten := by rw [hgm]
          _ = g ++ (w ++ ms.flatten) := by simp [List.append_assoc]
          _ = g ++ (g' ++ w) := by rw [hgs]
          _ = (g ++ g') ++ w := by simp [List.append_assoc]
      · have hg_len : g.length = m.length := by
          have := congrArg List.length hgm; simp [List.length_append] at this; omega
        simp [List.length_append, hg_len, hgl]
  have hinv : modifiedMove F B w = X := by
    -- Helper: `g ∈ G₁` iff `g ++ w` is a first piece; `m ∈ D₀` iff `w ++ m` is a middle piece; `u ∈ D₁` iff `w ++ u` is a last piece!
    have hG1_first : ∀ {g : List A}, g ∈ leftQ1 B w →
        ∀ {a b : ℤ}, biSlice α a b = g ++ w →
        ∃ l i j : ℤ, isInterval X α a l ∧ biSlice α i j = w ∧ isAssignedCopy X α a l i j ∧
          b = j ∧ ∀ i' j' : ℤ, biSlice α i' j' = w → isAssignedCopy X α a l i' j' → i ≤ i' := by
      intro g ⟨hg, hgn0⟩ a b hab
      have hlt : a < b := by
        have := congrArg List.length hab; rw [biSlice_length, List.length_append] at this; omega
      have hn : isNewInterval X w α a b := (hnew_iff a b).mpr ⟨hlt, hab ▸ hg⟩
      have hsuf : w <:+ biSlice α a b := ⟨g, hab.symm⟩
      rcases hB_end_w hn hsuf with h1 | ⟨h₀, l₀, i₁, j₁, i₂, j₂, he, hw₁, ha₁, hw₂, ha₂, hlt₁₂, rfl, rfl, _⟩
      · exact h1
      · exfalso
        have hlen_w : w.length ≤ (g ++ w).length := by simp
        have hpref : w <+: g ++ w := by
          rw [← hab]
          refine isPrefix_iff_slice.mpr ⟨by rwa [hab], ?_⟩
          have e1 := assigned_end_eq_add ha₁.2.2.1.1.le hw₁
          have e2 := assigned_end_eq_add ha₂.2.2.1.1.le hw₂
          rw [biSlice_take α (by omega : a + (w.length : ℤ) ≤ b)]
          have : a + (w.length : ℤ) = j₁ := by omega
          rw [this, hw₁]
        obtain ⟨u, hu⟩ := hpref
        exact hgn0 ⟨u, by change w ++ u ∈ B; rwa [hu], hu.symm⟩
    have hD0_mid : ∀ {m : List A}, m ∈ rightQ0 B w →
        ∀ {a b : ℤ}, biSlice α a b = w ++ m →
        ∃ h₀ l₀ i₁ j₁ i₂ j₂ : ℤ, isInterval X α h₀ l₀ ∧
          biSlice α i₁ j₁ = w ∧ isAssignedCopy X α h₀ l₀ i₁ j₁ ∧
          biSlice α i₂ j₂ = w ∧ isAssignedCopy X α h₀ l₀ i₂ j₂ ∧
          i₁ < i₂ ∧ a = i₁ ∧ b = j₂ ∧
          ∀ i' j' : ℤ, biSlice α i' j' = w → isAssignedCopy X α h₀ l₀ i' j' → i₁ < i' → i₂ ≤ i' := by
      intro m ⟨g, hg, hgm⟩ a b hab
      have hlt : a < b := by
        have := congrArg List.length hab; rw [biSlice_length, List.length_append] at this; omega
      have hmemB : w ++ m ∈ B := by rw [hgm]; exact hg
      have hn : isNewInterval X w α a b := (hnew_iff a b).mpr ⟨hlt, hab ▸ hmemB⟩
      have hpref : w <+: biSlice α a b := ⟨m, hab.symm⟩
      have hsuf : w <:+ biSlice α a b := ⟨g, by rw [hab, hgm]⟩
      rcases hB_start_w hn hpref with ⟨h₀, i, j, he, hwi, hass, ha_eq, _⟩ | hmid
      · exfalso
        rw [ha_eq] at hsuf
        have hlen : w.length ≤ (b - i).toNat := by have := hsuf.length_le; rwa [biSlice_length] at this
        have hi_lt_b : i < b := by omega
        have : biSlice α (b - w.length) b = w := by
          have h1 := (isSuffix_iff_slice.mp hsuf).2
          rw [biSlice_length] at h1
          rw [biSlice_drop α (by omega)] at h1
          convert h1 using 2; omega
        exact hno_w_suf he hass hwi this
      · exact hmid
    have hD1_last : ∀ {u : List A}, u ∈ rightQ1 B w →
        ∀ {a b : ℤ}, biSlice α a b = w ++ u →
        ∃ h₀ i j : ℤ, isInterval X α h₀ b ∧ biSlice α i j = w ∧ isAssignedCopy X α h₀ b i j ∧
          a = i ∧ ∀ i' j' : ℤ, biSlice α i' j' = w → isAssignedCopy X α h₀ b i' j' → i' ≤ i := by
      intro u ⟨hu, hun0⟩ a b hab
      have hlt : a < b := by
        have := congrArg List.length hab; rw [biSlice_length, List.length_append] at this; omega
      have hn : isNewInterval X w α a b := (hnew_iff a b).mpr ⟨hlt, hab ▸ hu⟩
      have hpref : w <+: biSlice α a b := ⟨u, hab.symm⟩
      rcases hB_start_w hn hpref with h1 | ⟨h₀, l₀, i₁, j₁, i₂, j₂, he, hw₁, ha₁, hw₂, ha₂, hlt₁₂, rfl, rfl, _⟩
      · exact h1
      · exfalso
        have hlen_w : w.length ≤ (w ++ u).length := by simp
        have hsuf : w <:+ w ++ u := by
          rw [← hab]
          refine isSuffix_iff_slice.mpr ⟨by rwa [hab], ?_⟩
          have e1 := assigned_end_eq_add ha₁.2.2.1.1.le hw₁
          have e2 := assigned_end_eq_add ha₂.2.2.1.1.le hw₂
          have hle_d : a + ((biSlice α a b).length - w.length : ℕ) ≤ b := by rw [biSlice_length]; omega
          rw [biSlice_drop α hle_d, biSlice_length]
          have : a + ↑((b - a).toNat - w.length) = i₂ := by omega
          rw [this, hw₂]
        obtain ⟨g, hg⟩ := hsuf
        exact hun0 ⟨g, by change g ++ w ∈ B; rwa [hg], hg.symm⟩
    -- Helper: walk a `D₀*` chain inside a split interval `(h₀, l₀)`!
    have hwalk : ∀ {h₀ l₀ : ℤ} {M : List (List A)}, (∀ m ∈ M, m ∈ rightQ0 B w) →
        ∀ {i₁ j₁ : ℤ}, isInterval X α h₀ l₀ →
        biSlice α i₁ j₁ = w → isAssignedCopy X α h₀ l₀ i₁ j₁ →
        biSlice α i₁ (j₁ + M.flatten.length) = w ++ M.flatten →
        ∃ i₂ j₂ : ℤ, j₂ = j₁ + M.flatten.length ∧
          biSlice α i₂ j₂ = w ∧ isAssignedCopy X α h₀ l₀ i₂ j₂ := by
      intro h₀ l₀ M
      induction M with
      | nil =>
        intro _ i₁ j₁ _ hw₁ ha₁ _
        exact ⟨i₁, j₁, by simp, hw₁, ha₁⟩
      | cons m ms ih =>
        intro hM i₁ j₁ he hw₁ ha₁ hslice
        have hm : m ∈ rightQ0 B w := hM m (by simp)
        have hms : ∀ y ∈ ms, y ∈ rightQ0 B w := fun y hy => hM y (by simp [hy])
        have e1 := assigned_end_eq_add ha₁.2.2.1.1.le hw₁
        have hslice_m : biSlice α i₁ (j₁ + m.length) = w ++ m := by
          have h1 := congrArg (List.take (w.length + m.length)) hslice
          have hle : i₁ + ↑(w.length + m.length) ≤ j₁ + ↑(m :: ms).flatten.length := by
            simp only [List.flatten_cons, List.length_append]; omega
          rw [biSlice_take α hle] at h1
          have hrhs : (w ++ (m :: ms).flatten).take (w.length + m.length) = w ++ m := by
            have : w ++ (m :: ms).flatten = (w ++ m) ++ ms.flatten := by simp [List.append_assoc]
            rw [this, List.take_left' (by simp [List.length_append])]
          rw [hrhs] at h1
          convert h1 using 2; omega
        obtain ⟨h₀', l₀', i₁', j₁', i₂, j₂, he', hw₁', ha₁', hw₂, ha₂, hlt₁₂, hi_eq, hj_eq, _⟩ :=
          hD0_mid hm hslice_m
        have hj₁_eq : j₁' = j₁ := isInterval_unique_end hX.1 (hi_eq ▸ ha₁'.2.2.1) ha₁.2.2.1
        have he_eq : h₀' = h₀ ∧ l₀' = l₀ := by
          have hm1 := ((isAssignedCopy_iff_earliest hX hL he').mp ha₁').2.2.2
          have hm2 := ((isAssignedCopy_iff_earliest hX hL he).mp ha₁).2.2.2
          have hh : h₀' = h₀ := le_antisymm (hm1 h₀ l₀ he (hi_eq ▸ ha₁.1) (hj₁_eq ▸ ha₁.2.1))
            (hm2 h₀' l₀' he' (hi_eq ▸ ha₁'.1) (hj₁_eq ▸ ha₁'.2.1))
          subst hh; exact ⟨rfl, isInterval_unique_end hX.1 he' he⟩
        rw [he_eq.1, he_eq.2] at ha₂
        have hj₂_eq : j₂ = j₁ + m.length := hj_eq.symm
        have hlen_end : j₂ + ↑ms.flatten.length = j₁ + ↑(m :: ms).flatten.length := by
          simp only [hj₂_eq, List.flatten_cons, List.length_append]; omega
        have htail_slice : biSlice α i₂ (j₂ + ms.flatten.length) = w ++ ms.flatten := by
          have e2 := assigned_end_eq_add ha₂.2.2.1.1.le hw₂
          obtain ⟨g, _, hgm⟩ := hm
          have hglen : g.length = m.length := by
            have := congrArg List.length hgm; simp [List.length_append] at this; omega
          have hlen_i2 : (i₂ - i₁).toNat = m.length := by omega
          have hle_d : i₁ + ↑m.length ≤ j₁ + ↑(m :: ms).flatten.length := by
            simp only [List.flatten_cons, List.length_append]; omega
          have h1 := congrArg (List.drop m.length) hslice
          rw [biSlice_drop α hle_d] at h1
          have hrhs : (w ++ (m :: ms).flatten).drop m.length = w ++ ms.flatten := by
            calc (w ++ (m :: ms).flatten).drop m.length
                = ((w ++ m) ++ ms.flatten).drop m.length := by simp [List.append_assoc]
              _ = ((g ++ w) ++ ms.flatten).drop g.length := by rw [hgm, hglen]
              _ = (g ++ (w ++ ms.flatten)).drop g.length := by simp [List.append_assoc]
              _ = w ++ ms.flatten := List.drop_left
          rw [hrhs] at h1
          rw [← h1]; congr 1; omega
        obtain ⟨i_end, j_end, hj_end, hw_end, ha_end⟩ := ih hms he hw₂ ha₂ htail_slice
        exact ⟨i_end, j_end, by simp only [hj_end, hj₂_eq, List.flatten_cons, List.length_append]; omega, hw_end, ha_end⟩
    ext x
    constructor
    · rintro ⟨hv, hnotrem⟩
      rcases hv with (hvB | hxw) | ⟨hvF, g, hg1, m, ⟨M, hM, rfl⟩, u, hu1, rfl⟩
      · have hlt : (0 : ℤ) < x.length := Int.natCast_pos.mpr (List.length_pos_iff.mpr (hBne x hvB))
        obtain ⟨a, b, hab, hbv⟩ := exists_biSlice_of_mem hα (hBF hvB)
        have hab_lt : a < b := by
          have := congrArg List.length hbv; rw [biSlice_length] at this; omega
        have hn : isNewInterval X w α a b := (hnew_iff a b).mpr ⟨hab_lt, by rwa [hbv]⟩
        rcases hn with ⟨hi, _, _⟩ | ⟨l, i, j, he, hwi, hass, rfl, _⟩ |
            ⟨h₀, i, j, he, hwi, hass, rfl, _⟩ |
            ⟨h₀, l₀, i₁, j₁, i₂, j₂, he, hw₁, ha₁, hw₂, ha₂, hlt₁₂, ha_eq, hb_eq, _⟩
        · rw [← hbv]; exact hi.2
        · exfalso; apply hnotrem; left
          refine ⟨biSlice α a i, ?_, ?_⟩
          · change biSlice α a i ++ w ∈ B
            rw [← hwi, biSlice_append α hass.1.le hass.2.2.1.1.le, hbv]; exact hvB
          · rw [← hbv, ← hwi, biSlice_append α hass.1.le hass.2.2.1.1.le]
        · exfalso; apply hnotrem; right
          refine ⟨biSlice α j b, ?_, ?_⟩
          · change w ++ biSlice α j b ∈ B
            rw [← hwi, biSlice_append α hass.2.2.1.1.le hass.2.1.le, hbv]; exact hvB
          · rw [← hbv, ← hwi, biSlice_append α hass.2.2.1.1.le hass.2.1.le]
        · exfalso; apply hnotrem; left
          rw [ha_eq, hb_eq] at hbv
          refine ⟨biSlice α i₁ i₂, ?_, ?_⟩
          · change biSlice α i₁ i₂ ++ w ∈ B
            rw [← hw₂, biSlice_append α hlt₁₂.le ha₂.2.2.1.1.le, hbv]; exact hvB
          · rw [← hbv, ← hw₂, biSlice_append α hlt₁₂.le ha₂.2.2.1.1.le]
      · rw [hxw]; exact hw.1.1
      · -- Added word `g ++ w ++ M.flatten ++ u` reassembles to the enclosing `X`-interval!
        obtain ⟨a, b, hab, hbv⟩ := exists_biSlice_of_mem hα hvF
        have hlen_tot : (b - a).toNat = g.length + w.length + M.flatten.length + u.length := by
          have := congrArg List.length hbv; rw [biSlice_length] at this; simp only [List.length_append] at this; omega
        have hgw_slice : biSlice α a (a + (g ++ w).length) = g ++ w := by
          have h1 := congrArg (List.take (g ++ w).length) hbv
          rw [biSlice_take α (by simp only [List.length_append]; omega)] at h1
          rw [show g ++ w ++ M.flatten ++ u = (g ++ w) ++ (M.flatten ++ u) by simp [List.append_assoc],
            List.take_left] at h1
          exact h1
        obtain ⟨l₀, i₁, j₁, he₀, hw₁, ha₁, hj₁_eq, _⟩ := hG1_first hg1 hgw_slice
        have e1 := assigned_end_eq_add ha₁.2.2.1.1.le hw₁
        have hlen_g : i₁ = a + g.length := by
          simp only [List.length_append] at hj₁_eq; omega
        have hmid_slice : biSlice α i₁ (j₁ + M.flatten.length) = w ++ M.flatten := by
          have h1 := congrArg (fun x => slice x g.length (g.length + (w ++ M.flatten).length)) hbv
          rw [biSlice_slice α (by simp only [List.length_append]; omega)] at h1
          have h2 : slice (g ++ w ++ M.flatten ++ u) g.length (g.length + (w ++ M.flatten).length) = w ++ M.flatten := by
            simpa [List.append_assoc] using slice_of_append g (w ++ M.flatten) u
          rw [h2] at h1
          have ha1 : a + ↑g.length = i₁ := hlen_g.symm
          have hb1 : a + ↑(g.length + (w ++ M.flatten).length) = j₁ + ↑M.flatten.length := by
            simp [List.length_append] at hj₁_eq ⊢; omega
          rwa [ha1, hb1] at h1
        obtain ⟨i₂, j₂, hj₂_eq, hw₂, ha₂⟩ := hwalk hM he₀ hw₁ ha₁ hmid_slice
        have e2 := assigned_end_eq_add ha₂.2.2.1.1.le hw₂
        have hlen_i2 : (i₂ - a).toNat = g.length + M.flatten.length := by
          simp only [List.length_append] at hj₁_eq; omega
        have hlast_slice : biSlice α i₂ b = w ++ u := by
          have h1 := congrArg (List.drop (i₂ - a).toNat) hbv
          rw [biSlice_drop α (by omega)] at h1
          have hdrop_eq : (g ++ w ++ M.flatten ++ u).drop (g.length + M.flatten.length) = w ++ u := by
            obtain ⟨g', hg', hgl'⟩ := hQ0_comm hM
            calc (g ++ w ++ M.flatten ++ u).drop (g.length + M.flatten.length)
                = (g ++ (w ++ M.flatten) ++ u).drop (g.length + M.flatten.length) := by simp [List.append_assoc]
              _ = (g ++ (g' ++ w) ++ u).drop (g.length + M.flatten.length) := by rw [hg']
              _ = ((g ++ g') ++ (w ++ u)).drop (g ++ g').length := by
                    simp [List.append_assoc, List.length_append, hgl']
              _ = w ++ u := List.drop_left
          rw [hlen_i2, hdrop_eq] at h1
          have ha2 : a + ↑(i₂ - a).toNat = i₂ := by omega
          rw [hlen_i2] at ha2; rwa [ha2] at h1
        obtain ⟨h₀', i₂', j₂', he₀', hw₂', ha₂', hi₂_eq, _⟩ := hD1_last hu1 hlast_slice
        have hj₂_eq' : j₂' = j₂ := isInterval_unique_end hX.1 (hi₂_eq ▸ ha₂'.2.2.1) ha₂.2.2.1
        have he_eq : h₀' = a ∧ b = l₀ := by
          have hm1 := ((isAssignedCopy_iff_earliest hX hL he₀').mp ha₂').2.2.2
          have hm2 := ((isAssignedCopy_iff_earliest hX hL he₀).mp ha₂).2.2.2
          have hh : h₀' = a := le_antisymm (hm1 a l₀ he₀ (hi₂_eq ▸ ha₂.1) (hj₂_eq' ▸ ha₂.2.1))
            (hm2 h₀' b he₀' (hi₂_eq ▸ ha₂'.1) (hj₂_eq' ▸ ha₂'.2.1))
          subst hh; exact ⟨rfl, isInterval_unique_end hX.1 he₀' he₀⟩
        rw [he_eq.2] at hbv
        exact hbv ▸ he₀.2
    · -- Reverse direction: every `x ∈ X` lies in `modifiedMove F B w`!
      intro hxX
      by_cases hxw : x = w
      · rw [hxw]
        refine ⟨Or.inl (Or.inr rfl), ?_⟩
        rintro (⟨g, hg, heq⟩ | ⟨u, hu, heq⟩)
        · have hgne : g ≠ [] := fun h0 => hw_not_B (by
            change g ++ w ∈ B at hg; rw [h0, List.nil_append] at hg; exact hg)
          have hgp := List.length_pos_iff.mpr hgne; have h1 := congrArg List.length heq
          rw [List.length_append] at h1; omega
        · have hune : u ≠ [] := fun h0 => hw_not_B (by
            change w ++ u ∈ B at hu; rw [h0, List.append_nil] at hu; exact hu)
          have hup := List.length_pos_iff.mpr hune; have h1 := congrArg List.length heq
          rw [List.length_append] at h1; omega
      · obtain ⟨h, l, hhl, hxl⟩ := exists_biSlice_of_mem hα (hXF hxX)
        have he : isInterval X α h l := ⟨by
          have := List.length_pos_iff.mpr (hX.1.1 x hxX)
          have := congrArg List.length hxl; rw [biSlice_length] at this; omega, by rwa [hxl]⟩
        let copies := {q : ℤ × ℤ | biSlice α q.1 q.2 = w ∧ isAssignedCopy X α h l q.1 q.2}
        have hfin_c : copies.Finite := assigned_copies_finite h l
        by_cases hne : copies.Nonempty
        · -- `x` is split into first (`G₁ w`), middle (`D₀*`), and last (`w D₁`)!
          have hbuild : ∀ (n : ℕ) (i₁ j₁ : ℤ),
              biSlice α i₁ j₁ = w → isAssignedCopy X α h l i₁ j₁ →
              {q ∈ copies | i₁ < q.1}.ncard ≤ n →
              ∃ (L : List (List A)) (u : List A),
                (∀ m ∈ L, m ∈ rightQ0 B w) ∧ u ∈ rightQ1 B w ∧
                biSlice α i₁ l = w ++ L.flatten ++ u := by
            intro n
            induction n with
            | zero =>
              intro i₁ j₁ hw₁ ha₁ hcard
              have hemp : {q ∈ copies | i₁ < q.1} = ∅ := by
                by_contra hne'
                have hne_s : {q ∈ copies | i₁ < q.1}.Nonempty := Set.ne_empty_iff_nonempty.mp hne'
                have hfin_s : {q ∈ copies | i₁ < q.1}.Finite := hfin_c.subset fun _ h' => h'.1
                have hpos : 0 < {q ∈ copies | i₁ < q.1}.ncard := (Set.ncard_pos (hs := hfin_s)).mpr hne_s
                omega
              have hlast : isNewInterval X w α i₁ l :=
                Or.inr (Or.inr (Or.inl ⟨h, i₁, j₁, he, hw₁, ha₁, rfl, fun i' j' hw' ha' => by
                  by_contra hgt; push Not at hgt
                  have : (i', j') ∈ {q ∈ copies | i₁ < q.1} := ⟨⟨hw', ha'⟩, hgt⟩
                  rw [hemp] at this; exact this⟩))
              have hmemB : w ++ biSlice α j₁ l ∈ B := by
                have := ((hnew_iff i₁ l).mp hlast).2
                rwa [← biSlice_append α ha₁.2.2.1.1.le ha₁.2.1.le, hw₁] at this
              have hnot0 : biSlice α j₁ l ∉ rightQ0 B w := by
                rintro ⟨g, hg, hgm⟩
                have hsuf : w <:+ biSlice α i₁ l := ⟨g, by
                  rw [← biSlice_append α ha₁.2.2.1.1.le ha₁.2.1.le, hw₁, hgm]⟩
                have hlen : w.length ≤ (l - i₁).toNat := by have := hsuf.length_le; rwa [biSlice_length] at this
                have hi_lt_l : i₁ < l := by omega
                have : biSlice α (l - w.length) l = w := by
                  have h1 := (isSuffix_iff_slice.mp hsuf).2
                  rw [biSlice_length] at h1
                  rw [biSlice_drop α (by omega)] at h1
                  convert h1 using 2; omega
                exact hno_w_suf he ha₁ hw₁ this
              exact ⟨[], biSlice α j₁ l, by simp, ⟨hmemB, hnot0⟩, by
                simp only [List.flatten_nil, List.append_nil]
                rw [← hw₁, biSlice_append α ha₁.2.2.1.1.le ha₁.2.1.le]⟩
            | succ k ih =>
              intro i₁ j₁ hw₁ ha₁ hcard
              let nexts := {q ∈ copies | i₁ < q.1}
              have hfin_n : nexts.Finite := hfin_c.subset fun _ h' => h'.1
              by_cases hne_n : nexts.Nonempty
              · obtain ⟨⟨i₂, j₂⟩, hmS, hfst⟩ :=
                  Finset.mem_image.mp (Finset.min'_mem (hfin_n.toFinset.image Prod.fst)
                    ((hfin_n.toFinset_nonempty.mpr hne_n).image _))
                have hm := hfin_n.mem_toFinset.mp hmS
                have hmid : isNewInterval X w α i₁ j₂ :=
                  Or.inr (Or.inr (Or.inr ⟨h, l, i₁, j₁, i₂, j₂, he, hw₁, ha₁, hm.1.1, hm.1.2, hm.2,
                    rfl, rfl, fun i' j' hw' ha' hlt' => by
                      dsimp only at hfst; rw [hfst]
                      exact Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst
                        (hfin_n.mem_toFinset.mpr (show (i', j') ∈ nexts from ⟨⟨hw', ha'⟩, hlt'⟩)))⟩))
                have hmidB : biSlice α i₁ j₂ ∈ B := ((hnew_iff i₁ j₂).mp hmid).2
                have hm_q0 : biSlice α j₁ j₂ ∈ rightQ0 B w := by
                  refine ⟨biSlice α i₁ i₂, ?_, ?_⟩
                  · change biSlice α i₁ i₂ ++ w ∈ B
                    rwa [← hm.1.1, biSlice_append α hm.2.le hm.1.2.2.2.1.1.le]
                  · have e1 := assigned_end_eq_add ha₁.2.2.1.1.le hw₁
                    have e2 := assigned_end_eq_add hm.1.2.2.2.1.1.le hm.1.1
                    have hlt12 : i₁ < i₂ := hm.2
                    have h1 := biSlice_append α ha₁.2.2.1.1.le (by omega : j₁ ≤ j₂)
                    have h2 := biSlice_append α hlt12.le hm.1.2.2.2.1.1.le
                    rw [hw₁] at h1; rw [hm.1.1] at h2
                    exact (h1.trans h2.symm)
                have hsub_n : {q ∈ copies | i₂ < q.1} ⊆ nexts \ {(i₂, j₂)} := by
                  rintro q ⟨hq, hlt⟩
                  refine ⟨⟨hq, lt_trans hm.2 hlt⟩, ?_⟩
                  intro heq; simp only [Set.mem_singleton_iff] at heq; subst heq; exact lt_irrefl _ hlt
                have hlt_card : {q ∈ copies | i₂ < q.1}.ncard ≤ k := by
                  have h1 := Set.ncard_le_ncard hsub_n (hfin_n.subset Set.sdiff_subset)
                  have hmem_n : (i₂, j₂) ∈ nexts := hm
                  have h2 := Set.ncard_sdiff_singleton_add_one (s := nexts) hmem_n hfin_n
                  have h3 : nexts.ncard ≤ k + 1 := hcard
                  omega
                obtain ⟨L, u, hL', hu', hrest⟩ := ih i₂ j₂ hm.1.1 hm.1.2 hlt_card
                refine ⟨biSlice α j₁ j₂ :: L, u, ?_, hu', ?_⟩
                · intro y hy; rcases List.mem_cons.mp hy with rfl | hy'
                  · exact hm_q0
                  · exact hL' y hy'
                · have hdecomp : biSlice α i₁ l = biSlice α i₁ i₂ ++ biSlice α i₂ l :=
                    (biSlice_append α hm.2.le (by have := hm.1.2.2.1; have := hm.1.2.2.2.1.1; omega)).symm
                  rw [hdecomp, hrest]
                  have hgm : biSlice α i₁ i₂ ++ w = w ++ biSlice α j₁ j₂ := by
                    have e1 := assigned_end_eq_add ha₁.2.2.1.1.le hw₁
                    have e2 := assigned_end_eq_add hm.1.2.2.2.1.1.le hm.1.1
                    have hlt12 : i₁ < i₂ := hm.2
                    have h1 := biSlice_append α hlt12.le hm.1.2.2.2.1.1.le
                    have h2 := biSlice_append α ha₁.2.2.1.1.le (by omega : j₁ ≤ j₂)
                    rw [hm.1.1] at h1; rw [hw₁] at h2
                    exact h1.trans h2.symm
                  calc biSlice α i₁ i₂ ++ (w ++ L.flatten ++ u)
                      = (biSlice α i₁ i₂ ++ w) ++ L.flatten ++ u := by simp [List.append_assoc]
                    _ = (w ++ biSlice α j₁ j₂) ++ L.flatten ++ u := by rw [hgm]
                    _ = w ++ (biSlice α j₁ j₂ :: L).flatten ++ u := by simp [List.append_assoc]
              · have hemp : {q ∈ copies | i₁ < q.1} = ∅ := Set.not_nonempty_iff_eq_empty.mp hne_n
                have hlast : isNewInterval X w α i₁ l :=
                  Or.inr (Or.inr (Or.inl ⟨h, i₁, j₁, he, hw₁, ha₁, rfl, fun i' j' hw' ha' => by
                    by_contra hgt; push Not at hgt
                    have : (i', j') ∈ {q ∈ copies | i₁ < q.1} := ⟨⟨hw', ha'⟩, hgt⟩
                    rw [hemp] at this; exact this⟩))
                have hmemB : w ++ biSlice α j₁ l ∈ B := by
                  have := ((hnew_iff i₁ l).mp hlast).2
                  rwa [← biSlice_append α ha₁.2.2.1.1.le ha₁.2.1.le, hw₁] at this
                have hnot0 : biSlice α j₁ l ∉ rightQ0 B w := by
                  rintro ⟨g, hg, hgm⟩
                  have hsuf : w <:+ biSlice α i₁ l := ⟨g, by
                    rw [← biSlice_append α ha₁.2.2.1.1.le ha₁.2.1.le, hw₁, hgm]⟩
                  have hlen : w.length ≤ (l - i₁).toNat := by have := hsuf.length_le; rwa [biSlice_length] at this
                  have hi_lt_l : i₁ < l := by omega
                  have : biSlice α (l - w.length) l = w := by
                    have h1 := (isSuffix_iff_slice.mp hsuf).2
                    rw [biSlice_length] at h1
                    rw [biSlice_drop α (by omega)] at h1
                    convert h1 using 2; omega
                  exact hno_w_suf he ha₁ hw₁ this
                exact ⟨[], biSlice α j₁ l, by simp, ⟨hmemB, hnot0⟩, by
                  simp only [List.flatten_nil, List.append_nil]
                  rw [← hw₁, biSlice_append α ha₁.2.2.1.1.le ha₁.2.1.le]⟩
          obtain ⟨⟨i₁, j₁⟩, hm₁, hfst₁⟩ :=
            Finset.mem_image.mp (Finset.min'_mem (hfin_c.toFinset.image Prod.fst)
              ((hfin_c.toFinset_nonempty.mpr hne).image _))
          have hc₁ := hfin_c.mem_toFinset.mp hm₁
          have hfirst : isNewInterval X w α h j₁ :=
            Or.inr (Or.inl ⟨l, i₁, j₁, he, hc₁.1, hc₁.2, rfl, fun i' j' hw' ha' => by
              dsimp only at hfst₁; rw [hfst₁]
              exact Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst
                (hfin_c.mem_toFinset.mpr (show (i', j') ∈ copies from ⟨hw', ha'⟩)))⟩)
          have hgB : biSlice α h i₁ ++ w ∈ B := by
            have := ((hnew_iff h j₁).mp hfirst).2
            rwa [← biSlice_append α hc₁.2.1.le hc₁.2.2.2.1.1.le, hc₁.1] at this
          have hg_not0 : biSlice α h i₁ ∉ leftQ0 B w := by
            rintro ⟨u, _, hgu⟩
            have hpref : w <+: biSlice α h j₁ := ⟨u, by
              rw [← biSlice_append α hc₁.2.1.le hc₁.2.2.2.1.1.le, hc₁.1, hgu]⟩
            have hlen := hpref.length_le
            have : biSlice α h (h + w.length) = w := by
              have h1 := (isPrefix_iff_slice.mp hpref).2
              rwa [biSlice_take α (by rw [biSlice_length] at hlen; omega)] at h1
            exact hno_w_pref he hc₁.2 hc₁.1 this
          obtain ⟨L, u, hL', hu', hrest⟩ := hbuild copies.ncard i₁ j₁ hc₁.1 hc₁.2
            (Set.ncard_le_ncard (fun _ h' => h'.1) hfin_c)
          have hx_eq : x = biSlice α h i₁ ++ w ++ L.flatten ++ u := by
            rw [← hxl, ← biSlice_append α hc₁.2.1.le (by have := hc₁.2.2.1; have := hc₁.2.2.2.1.1; omega), hrest]
            simp [List.append_assoc]
          refine ⟨Or.inr ⟨hXF hxX, biSlice α h i₁, ⟨hgB, hg_not0⟩, L.flatten, ⟨L, hL', rfl⟩, u, hu', hx_eq⟩, ?_⟩
          rintro (⟨g, hg, heq⟩ | ⟨u', hu', heq⟩)
          · have hlen_g := congrArg List.length heq
            have : biSlice α (l - w.length) l = w := by
              have hsuf : w <:+ x := ⟨g, heq.symm⟩
              have hxlen : x.length = (l - h).toNat := by rw [← hxl, biSlice_length]
              have hwle : w.length ≤ x.length := by rw [List.length_append] at hlen_g; omega
              have h1 := (isSuffix_iff_slice.mp hsuf).2
              rw [← hxl, biSlice_length] at h1
              rw [biSlice_drop α (by omega)] at h1
              convert h1 using 2; omega
            exact hno_w_suf he hc₁.2 hc₁.1 this
          · have hlen_u := congrArg List.length heq
            have : biSlice α h (h + w.length) = w := by
              have hxlen : x.length = (l - h).toNat := by rw [← hxl, biSlice_length]
              have hwle : w.length ≤ x.length := by rw [List.length_append] at hlen_u; omega
              have hpref : w <+: x := ⟨u', heq.symm⟩
              have h1 := (isPrefix_iff_slice.mp hpref).2
              rw [← hxl] at h1
              rw [biSlice_take α (by omega)] at h1
              exact h1
            exact hno_w_pref he hc₁.2 hc₁.1 this
        · -- `x` is retained in `B`, and not in `G w ∪ w D`!
          have hxB : x ∈ B := by
            rw [← hxl]
            exact ((hnew_iff h l).mp (Or.inl ⟨he, by rwa [hxl], fun ⟨i, j, hw', ha'⟩ => hne ⟨(i, j), hw', ha'⟩⟩)).2
          refine ⟨Or.inl (Or.inl hxB), ?_⟩
          rintro (⟨g, hg, heq⟩ | ⟨u, hu, heq⟩)
          · exact (hnot_ret_ends_w he (by rwa [hxl])).1 ⟨g, by rw [hxl]; exact heq.symm⟩
          · exact (hnot_ret_ends_w he (by rwa [hxl])).2 ⟨u, by rw [hxl]; exact heq.symm⟩
  exact ⟨hBfin, hfac, hBmax, hBdeg, hproper, hinv⟩

end BifixTransformations
