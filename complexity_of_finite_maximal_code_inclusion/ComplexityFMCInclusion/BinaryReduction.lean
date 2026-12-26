module

public import ComplexityFMCInclusion.TM2Algorithms
public import ComplexityFMCInclusion.BinaryConstruction
public import ComplexityFMCInclusion.BinaryPositive
public import ComplexityFMCInclusion.BinaryColorRecovery
public import ComplexityFMCInclusion.SourceHardness
public import ReutenauerFactorization.Corollaries

/-!
# Theorem 2 (`thm:binary`): NP-Completeness of Binary Log-Bounded Finite Maximal Code Inclusion

This module formalizes **Theorem 2 (`\label{thm:binary}`)** from Section 4 of
*Complexity of finite maximal code inclusion*:

1. **Alphabet Transport (`AB ≃ Fin 2`)**:
   Equivalences between ordinary / positive `≤ L` finite maximal code completions over
   `AB` and over `Fin 2` (`hasFMCCompletionCap_fin2_iff`, `hasPosFMCCompletionCap_fin2_iff`),
   via `ReutenauerFactorization.FPS.restrictRingHom` and `reutenauer_subalphabet_inj`.
2. **Correctness & Quantitative Guarantees of `binaryReductionDict`**:
   For every finite simple graph `G : GraphInst`, the dictionary `D := binaryReductionDict G`
   produced by `binaryReductionMap` / `binaryReductionCapMap` is nonempty, uniquely decipherable
   (`IsCode`), satisfies `maxLen D = 2 * P.p + 3 * (2 * P.r) - 1 ≥ 1` and the logarithmic
   density promise `2 ^ maxLen D ≤ D.length ^ 15`, and satisfies
   `binaryReduction_correct`:
   `(G.toSimpleGraph).Colorable 3 ↔ HasFMCCompletionCap (maxLen D) 2 (binListToFin2Set D) ↔`
   `HasPosFMCCompletionCap (maxLen D) 2 (binListToFin2Set D)`.
3. **NP-Completeness (Theorem 2)**:
   - `theorem_2_binary_samelen_ordinary_np_complete`
   - `theorem_2_binary_samelen_positive_np_complete`
   - `theorem_2_binary_cap_ordinary_np_complete`
   - `theorem_2_binary_cap_positive_np_complete`
   - `theorem_2_binary` (bundled Theorem 2).
-/

set_option autoImplicit false


@[expose] public section

namespace ComplexityFMCInclusion

open BinaryNonfreeFactorization BinaryNonfreeFactorization.AB
open ReutenauerFactorization BoundedCodeFactors

section AlphabetTransport

theorem fin2ToAB_inj : Function.Injective fin2ToAB := fun x y h => by
  have := congrArg abToFin2 h
  simpa using this

theorem restrictRingHom_char {A B R : Type*} [Semiring R] (ι : B → A)
    (C : Set (List A)) :
    FPS.restrictRingHom ι (FPS.char C : FPS A R) = FPS.char (List.map ι ⁻¹' C) := by
  classical
  ext w
  rw [FPS.restrictRingHom_coeff, FPS.char_coeff, FPS.char_coeff]
  rfl

theorem restrictRingHom_alpha {A B R : Type*} [Semiring R] (ι : B → A) :
    FPS.restrictRingHom ι (FPS.alpha A : FPS A R) = FPS.alpha B := by
  ext w
  simp [FPS.restrictRingHom_coeff, FPS.alpha_coeff]

theorem map_fin2ToAB_abToFin2 (u : List AB) :
    (u.map abToFin2).map fin2ToAB = u := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id' u]
  exact List.map_congr_left fun c _ => fin2ToAB_abToFin2 c

theorem map_abToFin2_fin2ToAB (w : List (Fin 2)) :
    (w.map fin2ToAB).map abToFin2 = w := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id' w]
  exact List.map_congr_left fun i _ => abToFin2_fin2ToAB i

theorem preimage_fin2ToAB_finset (S : Finset (List AB)) :
    List.map fin2ToAB ⁻¹' (S : Set (List AB)) =
      ((S.image (List.map abToFin2) : Finset (List (Fin 2))) : Set (List (Fin 2))) := by
  ext w
  simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_image]
  constructor
  · intro hw
    exact ⟨w.map fin2ToAB, hw, map_abToFin2_fin2ToAB w⟩
  · rintro ⟨u, hu, rfl⟩
    simpa [map_fin2ToAB_abToFin2 u] using hu

theorem preimage_abToFin2_finset (S : Finset (List (Fin 2))) :
    List.map abToFin2 ⁻¹' (S : Set (List (Fin 2))) =
      ((S.image (List.map fin2ToAB) : Finset (List AB)) : Set (List AB)) := by
  ext w
  simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_image]
  constructor
  · intro hw
    exact ⟨w.map abToFin2, hw, map_fin2ToAB_abToFin2 w⟩
  · rintro ⟨u, hu, rfl⟩
    simpa [map_abToFin2_fin2ToAB u] using hu

theorem binListToFin2Set_eq_preimage (D : List (List AB)) :
    binListToFin2Set D = List.map fin2ToAB ⁻¹' ({w | w ∈ D} : Set (List AB)) := by
  ext w
  simp only [binListToFin2Set, Set.mem_preimage]
  constructor
  · rintro ⟨d, hd, rfl⟩
    simpa [map_fin2ToAB_abToFin2 d] using hd
  · intro hw
    exact ⟨w.map fin2ToAB, hw, map_abToFin2_fin2ToAB w⟩

theorem hasFMCCompletionCap_fin2_iff (L : ℕ) (D : Set (List AB)) :
    HasFMCCompletionCap L 2 (List.map fin2ToAB ⁻¹' D) ↔
      ∃ C : Set (List AB), C.Finite ∧ IsMaximalCode C ∧ D ⊆ C ∧ ∀ w ∈ C, w.length ≤ L := by
  constructor
  · rintro ⟨C₂, hC₂fin, hC₂max, hDC₂, hC₂len⟩
    obtain ⟨Cfin, Cmax, _⟩ := reutenauer_subalphabet_inj abToFin2_inj hC₂max hC₂fin
    refine ⟨List.map abToFin2 ⁻¹' C₂, Cfin, Cmax, ?_, ?_⟩
    · intro w hw
      have hw₂ : w.map abToFin2 ∈ List.map fin2ToAB ⁻¹' D := by
        show (w.map abToFin2).map fin2ToAB ∈ D
        simpa [map_fin2ToAB_abToFin2 w] using hw
      exact hDC₂ hw₂
    · intro w hw
      have hlen := hC₂len (w.map abToFin2) hw
      simpa using hlen
  · rintro ⟨C, hCfin, hCmax, hDC, hClen⟩
    obtain ⟨C₂fin, C₂max, _⟩ := reutenauer_subalphabet_inj fin2ToAB_inj hCmax hCfin
    refine ⟨List.map fin2ToAB ⁻¹' C, C₂fin, C₂max, ?_, ?_⟩
    · intro w hw
      exact hDC hw
    · intro w hw
      have hlen := hClen (w.map fin2ToAB) hw
      simpa using hlen

theorem hasPosFMCCompletionCap_fin2_iff (L : ℕ) (D : Set (List AB)) :
    HasPosFMCCompletionCap L 2 (List.map fin2ToAB ⁻¹' D) ↔
      ∃ C : Set (List AB), C.Finite ∧ IsMaximalCode C ∧ D ⊆ C ∧ (∀ w ∈ C, w.length ≤ L) ∧
        ∃ P Q : Finset (List AB), [] ∈ P ∧ [] ∈ Q ∧
          (FPS.char C : FPS AB ℤ) - 1 =
            FPS.char (P : Set (List AB)) * (FPS.alpha AB - 1) * FPS.char (Q : Set (List AB)) := by
  constructor
  · rintro ⟨C₂, hC₂fin, hC₂max, hDC₂, hC₂len, P₂, Q₂, hP₂0, hQ₂0, hfac⟩
    obtain ⟨Cfin, Cmax, _⟩ := reutenauer_subalphabet_inj abToFin2_inj hC₂max hC₂fin
    refine ⟨List.map abToFin2 ⁻¹' C₂, Cfin, Cmax, ?_, ?_,
      P₂.image (List.map fin2ToAB), Q₂.image (List.map fin2ToAB), ?_, ?_, ?_⟩
    · intro w hw
      have hw₂ : w.map abToFin2 ∈ List.map fin2ToAB ⁻¹' D := by
        show (w.map abToFin2).map fin2ToAB ∈ D
        simpa [map_fin2ToAB_abToFin2 w] using hw
      exact hDC₂ hw₂
    · intro w hw
      have hlen := hC₂len (w.map abToFin2) hw
      simpa using hlen
    · exact Finset.mem_image.mpr ⟨[], hP₂0, rfl⟩
    · exact Finset.mem_image.mpr ⟨[], hQ₂0, rfl⟩
    · have hres := congrArg (FPS.restrictRingHom abToFin2) hfac
      rw [map_sub, map_one, map_mul, map_mul, map_sub, map_one,
        restrictRingHom_char, restrictRingHom_char, restrictRingHom_char, restrictRingHom_alpha,
        preimage_abToFin2_finset, preimage_abToFin2_finset] at hres
      exact hres
  · rintro ⟨C, hCfin, hCmax, hDC, hClen, P, Q, hP0, hQ0, hfac⟩
    obtain ⟨C₂fin, C₂max, _⟩ := reutenauer_subalphabet_inj fin2ToAB_inj hCmax hCfin
    refine ⟨List.map fin2ToAB ⁻¹' C, C₂fin, C₂max, ?_, ?_,
      P.image (List.map abToFin2), Q.image (List.map abToFin2), ?_, ?_, ?_⟩
    · intro w hw
      exact hDC hw
    · intro w hw
      have hlen := hClen (w.map fin2ToAB) hw
      simpa using hlen
    · exact Finset.mem_image.mpr ⟨[], hP0, rfl⟩
    · exact Finset.mem_image.mpr ⟨[], hQ0, rfl⟩
    · have hres := congrArg (FPS.restrictRingHom fin2ToAB) hfac
      rw [map_sub, map_one, map_mul, map_mul, map_sub, map_one,
        restrictRingHom_char, restrictRingHom_char, restrictRingHom_char, restrictRingHom_alpha,
        preimage_fin2ToAB_finset, preimage_fin2ToAB_finset] at hres
      exact hres

end AlphabetTransport

section BinaryReductionProperties

theorem binaryReductionDict_set_eq (G : GraphInst) :
    let P := chooseBinaryParams G.numVerts G.edges.length
    let ta := chooseTokenAssignment P G.numVerts G.edges.length
      (chooseBinaryParams_nm_le G.numVerts G.edges.length)
    ({w | w ∈ binaryReductionDict G} : Set (List AB)) =
      (D_bin P ta.d ta.e G.srcFn G.dstFn : Set (List AB)) := by
  ext w
  exact mem_binaryReductionDict G w

theorem binaryReductionDict_toFinset_eq (G : GraphInst) :
    let P := chooseBinaryParams G.numVerts G.edges.length
    let ta := chooseTokenAssignment P G.numVerts G.edges.length
      (chooseBinaryParams_nm_le G.numVerts G.edges.length)
    (binaryReductionDict G).toFinset = D_bin P ta.d ta.e G.srcFn G.dstFn := by
  ext w
  simp [mem_binaryReductionDict G w]

theorem binaryReductionDict_length_eq_card (G : GraphInst) :
    let P := chooseBinaryParams G.numVerts G.edges.length
    let ta := chooseTokenAssignment P G.numVerts G.edges.length
      (chooseBinaryParams_nm_le G.numVerts G.edges.length)
    (binaryReductionDict G).length = (D_bin P ta.d ta.e G.srcFn G.dstFn).card := by
  rw [← List.toFinset_card_of_nodup (binaryReductionDict_nodup G),
    binaryReductionDict_toFinset_eq G]

theorem binaryReductionDict_ne_nil (G : GraphInst) :
    binaryReductionDict G ≠ [] := by
  set P := chooseBinaryParams G.numVerts G.edges.length
  set ta := chooseTokenAssignment P G.numVerts G.edges.length
    (chooseBinaryParams_nm_le G.numVerts G.edges.length)
  have hlt := D_bin_card_gt_two_pow_k (src := G.srcFn) (dst := G.dstFn)
    ta.hd_pool ta.he_pool ta.hd_inj ta.he_inj ta.hde_disj
  have hlen : (binaryReductionDict G).length = (D_bin P ta.d ta.e G.srcFn G.dstFn).card :=
    binaryReductionDict_length_eq_card G
  have hpos : 0 < (binaryReductionDict G).length := by
    rw [hlen]
    exact lt_trans (Nat.pow_pos (by omega)) hlt
  exact List.ne_nil_of_length_pos hpos

theorem binaryReductionDict_isCode (G : GraphInst) :
    IsCode ({w | w ∈ binaryReductionDict G} : Set (List AB)) := by
  set P := chooseBinaryParams G.numVerts G.edges.length
  set ta := chooseTokenAssignment P G.numVerts G.edges.length
    (chooseBinaryParams_nm_le G.numVerts G.edges.length)
  have hsrc_dst : ∀ i : Fin G.edges.length, G.srcFn i ≠ G.dstFn i := by
    intro i heq
    have hwf := G.edges_wf _ (List.getElem_mem i.isLt)
    have hval := congrArg Fin.val heq
    dsimp [GraphInst.srcFn, GraphInst.dstFn] at hval
    omega
  rw [binaryReductionDict_set_eq G]
  exact D_bin_isCode ta.hd_pool ta.he_pool ta.hd_inj ta.he_inj ta.hde_disj hsrc_dst

theorem binaryReductionDict_maxLen (G : GraphInst) :
    let P := chooseBinaryParams G.numVerts G.edges.length
    maxLen (binaryReductionDict G) = 2 * P.p + 3 * (2 * P.r) - 1 := by
  set P := chooseBinaryParams G.numVerts G.edges.length
  set ta := chooseTokenAssignment P G.numVerts G.edges.length
    (chooseBinaryParams_nm_le G.numVerts G.edges.length)
  obtain ⟨hle, ⟨w₀, hw₀_mem, hw₀_len⟩⟩ :=
    D_bin_max_length (src := G.srcFn) (dst := G.dstFn) ta.hd_pool ta.he_pool
  obtain ⟨w₁, hw₁_mem, hw₁_len⟩ :=
    exists_mem_length_eq_maxLen (binaryReductionDict_ne_nil G)
  have hw₁_D : w₁ ∈ D_bin P ta.d ta.e G.srcFn G.dstFn :=
    (mem_binaryReductionDict G w₁).mp hw₁_mem
  have hw₀_dict : w₀ ∈ binaryReductionDict G :=
    (mem_binaryReductionDict G w₀).mpr hw₀_mem
  have h1 : maxLen (binaryReductionDict G) ≤ 2 * P.p + 3 * (2 * P.r) - 1 := by
    rw [← hw₁_len]
    exact hle w₁ hw₁_D
  have h2 : 2 * P.p + 3 * (2 * P.r) - 1 ≤ maxLen (binaryReductionDict G) := by
    rw [← hw₀_len]
    exact le_maxLen_of_mem hw₀_dict
  omega

theorem binaryReductionDict_one_le_maxLen (G : GraphInst) :
    1 ≤ maxLen (binaryReductionDict G) := by
  have hr4 : 4 ≤ (chooseBinaryParams G.numVerts G.edges.length).r :=
    (chooseBinaryParams G.numVerts G.edges.length).hr
  have hp29 : 29 ≤ (chooseBinaryParams G.numVerts G.edges.length).p :=
    (chooseBinaryParams G.numVerts G.edges.length).p_ge_29
  rw [binaryReductionDict_maxLen G]
  omega

theorem binaryReductionDict_log_bound (G : GraphInst) :
    2 ^ maxLen (binaryReductionDict G) ≤ (binaryReductionDict G).length ^ 15 := by
  set P := chooseBinaryParams G.numVerts G.edges.length
  set ta := chooseTokenAssignment P G.numVerts G.edges.length
    (chooseBinaryParams_nm_le G.numVerts G.edges.length)
  rw [binaryReductionDict_maxLen G, binaryReductionDict_length_eq_card G]
  exact D_bin_log_bound (src := G.srcFn) (dst := G.dstFn)
    ta.hd_pool ta.he_pool ta.hd_inj ta.he_inj ta.hde_disj

theorem binaryReductionDict_toFinset_log_bound (G : GraphInst) :
    2 ^ maxLen (binaryReductionDict G) ≤ (binaryReductionDict G).toFinset.card ^ 15 := by
  rw [List.toFinset_card_of_nodup (binaryReductionDict_nodup G)]
  exact binaryReductionDict_log_bound G

/-- **Correctness of the Section 4 binary reduction** on every graph `G : GraphInst`:
the produced dictionary `D := binaryReductionDict G` is nonempty, uniquely decipherable,
satisfies `1 ≤ maxLen D` and `2 ^ maxLen D ≤ D.toFinset.card ^ 15`, and `G` is 3-colorable iff `D` has an
ordinary finite maximal completion of max length `≤ maxLen D` iff `D` has a positive finite
maximal completion of max length `≤ maxLen D`. -/
theorem binaryReduction_correct (G : GraphInst) :
    let D := binaryReductionDict G
    D ≠ [] ∧
    IsCode ({w | w ∈ D} : Set (List AB)) ∧
    1 ≤ maxLen D ∧
    2 ^ maxLen D ≤ D.toFinset.card ^ 15 ∧
    ((G.toSimpleGraph).Colorable 3 ↔
      HasFMCCompletionCap (maxLen D) 2 (binListToFin2Set D)) ∧
    ((G.toSimpleGraph).Colorable 3 ↔
      HasPosFMCCompletionCap (maxLen D) 2 (binListToFin2Set D)) := by
  intro D
  set P := chooseBinaryParams G.numVerts G.edges.length
  set ta := chooseTokenAssignment P G.numVerts G.edges.length
    (chooseBinaryParams_nm_le G.numVerts G.edges.length)
  have hmax : maxLen D = 2 * P.p + 3 * (2 * P.r) - 1 := binaryReductionDict_maxLen G
  have hDset : ({w | w ∈ D} : Set (List AB)) = (D_bin P ta.d ta.e G.srcFn G.dstFn : Set (List AB)) :=
    binaryReductionDict_set_eq G
  have hbin : binListToFin2Set D =
      List.map fin2ToAB ⁻¹' (D_bin P ta.d ta.e G.srcFn G.dstFn : Set (List AB)) := by
    rw [binListToFin2Set_eq_preimage, hDset]
  have hcol_to_pos : (G.toSimpleGraph).Colorable 3 →
      HasPosFMCCompletionCap (maxLen D) 2 (binListToFin2Set D) := by
    intro hcol
    obtain ⟨χ, hχ⟩ := (GraphInst.colorable_three_iff G).mp hcol
    have hχ_edges : ∀ i : Fin G.edges.length, χ (G.srcFn i) ≠ χ (G.dstFn i) := by
      intro i
      have he := List.getElem_mem i.isLt
      exact hχ G.edges[i.val] he _ _
    obtain ⟨hCmax, ⟨P_set, Q_set, hP0, hQ0, hfac⟩, hDC, hClen⟩ :=
      binary_yes_positive_completion P ta G.srcFn G.dstFn χ hχ_edges
    rw [hbin, hasPosFMCCompletionCap_fin2_iff]
    refine ⟨(C_pos_set P ta G.srcFn G.dstFn χ : Set (List AB)),
      (C_pos_set P ta G.srcFn G.dstFn χ).finite_toSet, hCmax, hDC, ?_,
      P_set, Q_set, hP0, hQ0, hfac⟩
    intro w hw
    rw [hmax]
    exact hClen w hw
  have hpos_to_ord : HasPosFMCCompletionCap (maxLen D) 2 (binListToFin2Set D) →
      HasFMCCompletionCap (maxLen D) 2 (binListToFin2Set D) := by
    rintro ⟨C, hCfin, hCmax, hDC, hClen, _⟩
    exact ⟨C, hCfin, hCmax, hDC, hClen⟩
  have hord_to_col : HasFMCCompletionCap (maxLen D) 2 (binListToFin2Set D) →
      (G.toSimpleGraph).Colorable 3 := by
    intro hord
    rw [hbin, hasFMCCompletionCap_fin2_iff] at hord
    rcases hord with ⟨C, hCfin, hCmax, hDC, hClen⟩
    have hClen' : ∀ w ∈ C, w.length ≤ 2 * P.p + 3 * (2 * P.r) - 1 := by
      intro w hw
      rw [← hmax]
      exact hClen w hw
    obtain ⟨χ, hχ⟩ := binary_no_color_recovery P ta G.srcFn G.dstFn hCfin hCmax hDC hClen'
    refine (GraphInst.colorable_three_iff G).mpr ⟨χ, fun e he h₁ h₂ => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    exact hχ ⟨i, hi⟩
  refine ⟨binaryReductionDict_ne_nil G, binaryReductionDict_isCode G,
    binaryReductionDict_one_le_maxLen G, binaryReductionDict_toFinset_log_bound G,
    ⟨fun h => hpos_to_ord (hcol_to_pos h), hord_to_col⟩,
    ⟨hcol_to_pos, fun h => hord_to_col (hpos_to_ord h)⟩⟩

end BinaryReductionProperties

section ReductionsAndTheorem2

private theorem encodeGraph_injective : Function.Injective encodeGraph := by
  intro G₁ G₂ heq
  have hp := encodePair_injective heq
  have hverts : G₁.numVerts = G₂.numVerts := by
    have hlen := congrArg List.length hp.1
    simpa using hlen
  have hlist : G₁.edges.map (fun e => encodePair (natToBits e.1) (natToBits e.2)) =
      G₂.edges.map (fun e => encodePair (natToBits e.1) (natToBits e.2)) :=
    encodeList_injective hp.2
  have hedges : G₁.edges = G₂.edges := by
    refine List.map_injective_iff.mpr ?_ hlist
    intro e₁ e₂ he
    have hep := encodePair_injective he
    have h1 := congrArg bitsToNat hep.1
    have h2 := congrArg bitsToNat hep.2
    simp only [bitsToNat_natToBits] at h1 h2
    ext <;> assumption
  cases G₁
  cases G₂
  simp only at hverts hedges
  subst hverts
  subst hedges
  rfl

theorem encodeGraph_mem_language_iff (G : GraphInst) :
    encodeGraph G ∈ Graph3ColorableLanguage ↔ (G.toSimpleGraph).Colorable 3 := by
  constructor
  · rintro ⟨G', hG', hcol⟩
    have := encodeGraph_injective hG'
    subst this
    exact hcol
  · intro hcol
    exact ⟨G, rfl, hcol⟩

theorem nil_not_mem_binaryFMCInclusionSameLen :
    [] ∉ BinaryFMCInclusionSameLen := by
  rintro ⟨D, hD_ne, _, _, hnil, _⟩
  cases D with
  | nil => exact hD_ne rfl
  | cons d ds =>
    simp [encodeBinDict] at hnil

theorem nil_not_mem_binaryPosFMCInclusionSameLen :
    [] ∉ BinaryPosFMCInclusionSameLen := by
  rintro ⟨D, hD_ne, _, _, hnil, _⟩
  cases D with
  | nil => exact hD_ne rfl
  | cons d ds =>
    simp [encodeBinDict] at hnil

theorem nil_not_mem_binaryFMCInclusionCap :
    [] ∉ BinaryFMCInclusionCap := by
  rintro ⟨D, L, _, _, _, _, hnil, _⟩
  have hlen := congrArg List.length hnil
  simp only [List.length_nil, encodePair_length] at hlen
  omega

theorem nil_not_mem_binaryPosFMCInclusionCap :
    [] ∉ BinaryPosFMCInclusionCap := by
  rintro ⟨D, L, _, _, _, _, hnil, _⟩
  have hlen := congrArg List.length hnil
  simp only [List.length_nil, encodePair_length] at hlen
  omega

theorem polyManyOneReducible_graph3Color_binarySameLen :
    PolyManyOneReducible Graph3ColorableLanguage BinaryFMCInclusionSameLen := by
  refine ⟨binaryReductionMap, isPolyTimeFn_binaryReductionMap, fun x => ?_⟩
  by_cases hval : isValidGraph x = true
  · obtain ⟨G, rfl⟩ := (isValidGraph_iff x).mp hval
    rw [encodeGraph_mem_language_iff, binaryReductionMap_encodeGraph]
    have hcorr := binaryReduction_correct G
    dsimp only at hcorr
    rcases hcorr with ⟨hD_ne, hD_code, _, hD_log, hord, _⟩
    rw [hord]
    constructor
    · intro hcomp
      exact ⟨binaryReductionDict G, hD_ne, hD_code, hD_log, rfl, hcomp⟩
    · rintro ⟨D', _, _, _, h_enc, hcomp⟩
      have hD_eq : binaryReductionDict G = D' := encodeBinDict_inj h_enc
      rwa [hD_eq]
  · have hnot : x ∉ Graph3ColorableLanguage := by
      rintro ⟨G, rfl, _⟩
      exact hval ((isValidGraph_iff _).mpr ⟨G, rfl⟩)
    have hmap : binaryReductionMap x = [] := by
      unfold binaryReductionMap
      rw [ite_eq_right hval]
    rw [hmap]
    exact iff_of_false hnot nil_not_mem_binaryFMCInclusionSameLen

theorem polyManyOneReducible_graph3Color_binaryPosSameLen :
    PolyManyOneReducible Graph3ColorableLanguage BinaryPosFMCInclusionSameLen := by
  refine ⟨binaryReductionMap, isPolyTimeFn_binaryReductionMap, fun x => ?_⟩
  by_cases hval : isValidGraph x = true
  · obtain ⟨G, rfl⟩ := (isValidGraph_iff x).mp hval
    rw [encodeGraph_mem_language_iff, binaryReductionMap_encodeGraph]
    have hcorr := binaryReduction_correct G
    dsimp only at hcorr
    rcases hcorr with ⟨hD_ne, hD_code, _, hD_log, _, hpos⟩
    rw [hpos]
    constructor
    · intro hcomp
      exact ⟨binaryReductionDict G, hD_ne, hD_code, hD_log, rfl, hcomp⟩
    · rintro ⟨D', _, _, _, h_enc, hcomp⟩
      have hD_eq : binaryReductionDict G = D' := encodeBinDict_inj h_enc
      rwa [hD_eq]
  · have hnot : x ∉ Graph3ColorableLanguage := by
      rintro ⟨G, rfl, _⟩
      exact hval ((isValidGraph_iff _).mpr ⟨G, rfl⟩)
    have hmap : binaryReductionMap x = [] := by
      unfold binaryReductionMap
      rw [ite_eq_right hval]
    rw [hmap]
    exact iff_of_false hnot nil_not_mem_binaryPosFMCInclusionSameLen

theorem polyManyOneReducible_graph3Color_binaryCap :
    PolyManyOneReducible Graph3ColorableLanguage BinaryFMCInclusionCap := by
  refine ⟨binaryReductionCapMap, isPolyTimeFn_binaryReductionCapMap, fun x => ?_⟩
  by_cases hval : isValidGraph x = true
  · obtain ⟨G, rfl⟩ := (isValidGraph_iff x).mp hval
    rw [encodeGraph_mem_language_iff, binaryReductionCapMap_encodeGraph]
    have hcorr := binaryReduction_correct G
    dsimp only at hcorr
    rcases hcorr with ⟨hD_ne, hD_code, hL1, hD_log, hord, _⟩
    rw [hord]
    constructor
    · intro hcomp
      exact ⟨binaryReductionDict G, maxLen (binaryReductionDict G), hD_ne, hD_code, hL1, hD_log,
        rfl, hcomp⟩
    · rintro ⟨D', L', _, _, _, _, h_enc, hcomp⟩
      have hp := encodePair_injective h_enc
      have hD_eq : binaryReductionDict G = D' := encodeBinDict_inj hp.1
      have hL_eq : maxLen (binaryReductionDict G) = L' := by
        have hbits := congrArg bitsToNat hp.2
        simpa [bitsToNat_natToBits] using hbits
      subst hD_eq
      subst hL_eq
      exact hcomp
  · have hnot : x ∉ Graph3ColorableLanguage := by
      rintro ⟨G, rfl, _⟩
      exact hval ((isValidGraph_iff _).mpr ⟨G, rfl⟩)
    have hmap : binaryReductionCapMap x = [] := by
      unfold binaryReductionCapMap
      rw [ite_eq_right hval]
    rw [hmap]
    exact iff_of_false hnot nil_not_mem_binaryFMCInclusionCap

theorem polyManyOneReducible_graph3Color_binaryPosCap :
    PolyManyOneReducible Graph3ColorableLanguage BinaryPosFMCInclusionCap := by
  refine ⟨binaryReductionCapMap, isPolyTimeFn_binaryReductionCapMap, fun x => ?_⟩
  by_cases hval : isValidGraph x = true
  · obtain ⟨G, rfl⟩ := (isValidGraph_iff x).mp hval
    rw [encodeGraph_mem_language_iff, binaryReductionCapMap_encodeGraph]
    have hcorr := binaryReduction_correct G
    dsimp only at hcorr
    rcases hcorr with ⟨hD_ne, hD_code, hL1, hD_log, _, hpos⟩
    rw [hpos]
    constructor
    · intro hcomp
      exact ⟨binaryReductionDict G, maxLen (binaryReductionDict G), hD_ne, hD_code, hL1, hD_log,
        rfl, hcomp⟩
    · rintro ⟨D', L', _, _, _, _, h_enc, hcomp⟩
      have hp := encodePair_injective h_enc
      have hD_eq : binaryReductionDict G = D' := encodeBinDict_inj hp.1
      have hL_eq : maxLen (binaryReductionDict G) = L' := by
        have hbits := congrArg bitsToNat hp.2
        simpa [bitsToNat_natToBits] using hbits
      subst hD_eq
      subst hL_eq
      exact hcomp
  · have hnot : x ∉ Graph3ColorableLanguage := by
      rintro ⟨G, rfl, _⟩
      exact hval ((isValidGraph_iff _).mpr ⟨G, rfl⟩)
    have hmap : binaryReductionCapMap x = [] := by
      unfold binaryReductionCapMap
      rw [ite_eq_right hval]
    rw [hmap]
    exact iff_of_false hnot nil_not_mem_binaryPosFMCInclusionCap

/-- Theorem 2 (same-length ordinary variant): `BinaryFMCInclusionSameLen` is unconditionally
`NPComplete` (`InNP` and `NPHard`). -/
theorem theorem_2_binary_samelen_ordinary_np_complete :
    NPComplete BinaryFMCInclusionSameLen :=
  ⟨binaryFMCInclusionSameLen_inNP,
    graph3Colorable_npHard.of_polyManyOneReducible polyManyOneReducible_graph3Color_binarySameLen⟩

/-- Theorem 2 (same-length positive variant): `BinaryPosFMCInclusionSameLen` is unconditionally
`NPComplete` (`InNP` and `NPHard`). -/
theorem theorem_2_binary_samelen_positive_np_complete :
    NPComplete BinaryPosFMCInclusionSameLen :=
  ⟨binaryPosFMCInclusionSameLen_inNP,
    graph3Colorable_npHard.of_polyManyOneReducible polyManyOneReducible_graph3Color_binaryPosSameLen⟩

/-- Theorem 2 (explicit cap ordinary variant): `BinaryFMCInclusionCap` is unconditionally
`NPComplete` (`InNP` and `NPHard`). -/
theorem theorem_2_binary_cap_ordinary_np_complete :
    NPComplete BinaryFMCInclusionCap :=
  ⟨binaryFMCInclusionCap_inNP,
    graph3Colorable_npHard.of_polyManyOneReducible polyManyOneReducible_graph3Color_binaryCap⟩

/-- Theorem 2 (explicit cap positive variant): `BinaryPosFMCInclusionCap` is unconditionally
`NPComplete` (`InNP` and `NPHard`). -/
theorem theorem_2_binary_cap_positive_np_complete :
    NPComplete BinaryPosFMCInclusionCap :=
  ⟨binaryPosFMCInclusionCap_inNP,
    graph3Colorable_npHard.of_polyManyOneReducible polyManyOneReducible_graph3Color_binaryPosCap⟩

/-- **Theorem 2 (`thm:binary`)**: For nonempty binary codes `D` satisfying
`max_{w ∈ D} |w| ≤ 15 log₂ |D|` (resp. with a separate positive integer bound `L ≤ 15 log₂ |D|`,
where `|D| = D.toFinset.card` is the number of distinct codewords), ordinary and positive finite
maximal code inclusion with completion word length at most `maxLen D` (resp. `L`) are
unconditionally `NPComplete` (`InNP` and `NPHard`), with `Graph3ColorableLanguage` reducing in
polynomial time to each of the four languages and every reduced instance satisfying `D ≠ []`,
`IsCode D`, `1 ≤ maxLen D`, and `2 ^ maxLen D ≤ D.toFinset.card ^ 15`. -/
theorem theorem_2_binary :
    NPComplete BinaryFMCInclusionSameLen ∧
    NPComplete BinaryPosFMCInclusionSameLen ∧
    NPComplete BinaryFMCInclusionCap ∧
    NPComplete BinaryPosFMCInclusionCap ∧
    (∀ G : GraphInst,
      let D := binaryReductionDict G
      D ≠ [] ∧
      IsCode ({w | w ∈ D} : Set (List AB)) ∧
      1 ≤ maxLen D ∧
      2 ^ maxLen D ≤ D.toFinset.card ^ 15 ∧
      ((G.toSimpleGraph).Colorable 3 ↔
        HasFMCCompletionCap (maxLen D) 2 (binListToFin2Set D)) ∧
      ((G.toSimpleGraph).Colorable 3 ↔
        HasPosFMCCompletionCap (maxLen D) 2 (binListToFin2Set D))) :=
  ⟨theorem_2_binary_samelen_ordinary_np_complete,
   theorem_2_binary_samelen_positive_np_complete,
   theorem_2_binary_cap_ordinary_np_complete,
   theorem_2_binary_cap_positive_np_complete,
   binaryReduction_correct⟩

end ReductionsAndTheorem2

end ComplexityFMCInclusion
