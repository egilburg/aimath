module

public import DecidingAbstractFreenessFull.TwelveMarkerPCP
public import DecidingAbstractFreenessFull.CodimensionOne
public import DecidingAbstractFreenessFull.BinaryQuadraticClassification
public import DecidingAbstractFreenessFull.HomogeneousUpperBounds
public import DecidingAbstractFreenessFull.PresentationAndGrowth
public import DecidingAbstractFreenessFull.OneMarkerPaths
public import DecidingAbstractFreenessFull.TwelveMarkerPresentation

@[expose] public section

set_option autoImplicit false

/-!
# Undecidability of Abstract Freeness in Free Associative Algebras on Two Letters (Revised Full Manuscript)

Standalone entrypoint for the revised full manuscript.

## Claim-to-theorem map

1. **§1 Theorem 1 (Abstract freeness) & Ring-isomorphism / Finite-basis equivalence**:
   - Part 1: `undecidable_free_two_letter`, `undecidable_free_ring_two_letter`,
     `decidable_free_one_letter`, `decidable_free_ring_one_letter`
   - Part 2: `free_of_deg_le_one`, `undecidable_free_varAlph_quadBinom_codim12`,
     `decidable_deg_two_two_letter`, `computable_decider_quad_codim_le_one`,
     `codimOne_free_filteredHilbertSeries`
   - Part 3: `undecidable_bounded_deg_of_infinite`, `decidable_bounded_deg_of_fintype`,
     `undecidable_uniform_finExt_bounded_deg`, `least_undecidable_degree_ge_three`
   - Equivalence bridge: `isFreeRingSubalgebra_iff_isFreeAlgSubalgebra`,
     `isFreeAlgSubalgebra_iff_exists_fin_basis`
   - Concrete effective fields: `instEffectiveFieldRat`, `instEffectiveFieldFintype`

2. **§1–§2 & §6 Proposition 5 & Weighted Criteria**:
   - `quadratic_rewrite_criterion`, `weighted_rewrite_criterion`, `oneCell_acyclic_necessary`
   - `weighted_cycle_relation_lower_bound`, `weighted_fp_iff_finite_nonzero_cycles`,
     `weighted_cycle_canonical_relations`, `weighted_reciprocal_hilbertSeries`,
     `fourRuleExample_properties`

3. **§3 & Appendix A (PCP & Relation-Degree Lower Bounds — Corollary 4)**:
   - `pcpVerifier_cycle_iff_pcp`, `pcp12ToQuadBinom_spec`,
     `undecidable_free_two_letter_signedWordPairs`,
     `no_computable_relation_degree_bound_binary`, `no_computable_relation_degree_bound_quad`,
     `no_computable_relation_degree_bound_pcp12`, `no_computable_relation_degree_bound_pcp12_binary`

4. **§4 & Appendix C (Quadratic Classification, Binary Growth, Codimension One, Unary)**:
   - `binary_quad_classification`, `decidable_fp_deg_two_two_letter`,
     `rational_filteredHilbert_deg_two_two_letter`, `monomial_four_gen_nonfp_rational`
   - `filteredHilbertSeries_eq_hilbertSeries_of_homog`, `kolotov_anti_ideal`

5. **§5 & Appendix B ($\Pi^0_1$-Completeness of Homogeneous Abstract Freeness)**:
   - `pi01_complete_free_varAlph_quadBinom_codim12`, `pi01_complete_free_varAlph_homog`,
     `pi01_complete_free_two_letter_homog`, `pi01_complete_free_bounded_deg_infinite`,
     `pi01_complete_free_uniform_finExt`

6. **§6 Proposition 6 (Paths with One Marker & Binary Cubic Prefix-Code Specialization)**:
   - `prop6_oneMarker_presentations`, `oneMarker_filteredHilbertSeries_threeGen_case`
   - `prop6_binaryCubic_specialization`, `binaryCubicEmbed_injective`,
     `binaryCubic_mem_polyDeg_le_three`

7. **§1 Theorem 2 & §7 (Presentation and Hilbert-Series Growth $\Sigma^0_2$-Completeness + Separation)**:
   - `transcendental_of_infinite_support_arbitrarily_long_zero_gaps`
   - `sigma02_complete_fp_varAlph_quadBinom`, `sigma02_complete_ratHilbert_varAlph_quadBinom`,
     `sigma02_complete_algHilbert_varAlph_quadBinom`, `sigma02_sep_varAlph_quadBinom_nonfree_promised`
   - `sigma02_complete_fp_varAlph_homog_deg2`, `sigma02_complete_ratHilbert_varAlph_homog_deg2`,
     `sigma02_complete_algHilbert_varAlph_homog_deg2`
   - `sigma02_complete_fp_varAlph_homog`, `sigma02_complete_ratHilbert_varAlph_homog`,
     `sigma02_complete_algHilbert_varAlph_homog`
   - `sigma02_complete_fp_two_letter_homog`, `sigma02_complete_ratHilbert_two_letter_homog`,
     `sigma02_complete_algHilbert_two_letter_homog`, `sigma02_sep_two_letter_homog_nonfree_promised`
   - `sigma02_complete_fp_bounded_deg_infinite`, `sigma02_complete_ratHilbert_bounded_deg_infinite`,
     `sigma02_complete_algHilbert_bounded_deg_infinite`, `sigma02_sep_bounded_deg_infinite_nonfree_promised`
   - `sigma02_complete_fp_uniform_finExt`, `sigma02_complete_ratHilbert_uniform_finExt`,
     `sigma02_complete_algHilbert_uniform_finExt`, `sigma02_sep_uniform_finExt_nonfree_promised`
-/

namespace DecidingAbstractFreenessFull

open scoped Classical

/-! ### 1. $\Pi^0_1$-Completeness for Homogeneous Abstract Freeness (§5 Corollary) -/

section HomogPi01Completeness

theorem pi01_complete_free_varAlph_quadBinom_codim12
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    IsPi01Complete (fun x : QuadBinomCodim12Input =>
      IsFreeFinAlgSubalgebra (adjoinQuadBinom K x.1)) :=
  ⟨free_quadBinom_codim12_isPi01 K, pi01_hard_free_varAlph_quadBinom_codim12 K⟩

theorem pi01_complete_free_two_letter_homog
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    IsPi01Complete (fun Y : HomogTwoLetterInput K => FreeTwoLetterPred K Y.1) :=
  ⟨free_two_letter_homog_isPi01 K, pi01_hard_free_two_letter_homog K⟩

theorem pi01_complete_free_bounded_deg_infinite
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] [Infinite K] :
    ∃ d : ℕ, IsPi01Complete (fun Y : HomogBoundedDegInput K d =>
      FreeBoundedDegPred K d ⟨Y.1, fun g hg t ht => (Y.2 g hg).2 t ht⟩) := by
  obtain ⟨d, hhard⟩ := pi01_hard_free_bounded_deg_infinite K
  refine ⟨d, free_bounded_deg_homog_isPi01 K d, fun {β} _ Q hQ => ?_⟩
  exact hhard Q hQ

theorem pi01_complete_free_uniform_finExt (p : ℕ) [Fact p.Prime] :
    ∃ d : ℕ, IsPi01Complete (fun x : HomogBoundedFinExtInput p d =>
      FreeFinExtBoundedDegPred p d ⟨x.1, fun g hg t ht => (x.2 g hg).2 t ht⟩) := by
  obtain ⟨d, hhard⟩ := pi01_hard_free_uniform_finExt p
  exact ⟨d, free_uniform_finExt_homog_isPi01 p d, hhard⟩

end HomogPi01Completeness

/-! ### 2. $\Sigma^0_2$-Completeness for Presentation and Hilbert Series (Theorem 2) -/

section TheoremTwoCompleteness

theorem sigma02_complete_fp_varAlph_quadBinom
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    IsSigma02Complete (fun x : QuadBinomInput => IsFinitelyPresentedAlg K (adjoinQuadBinom K x)) := by
  refine ⟨fp_quadBinom_isSigma02 K, ?_⟩
  obtain ⟨red, hred, _, hiff⟩ := sigma02_hard_fp_varAlph_quadBinom_nonfree_promised K
  exact IsSigma02Hard.of_manyOneReducible ⟨red, hred, hiff⟩ finCodeDomain_sigma02_complete.2

theorem sigma02_complete_ratHilbert_varAlph_quadBinom
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    IsSigma02Complete (RatHilbertQuadBinomPred K) := by
  refine ⟨ratHilbert_quadBinom_isSigma02 K, ?_⟩
  obtain ⟨red, hred, _, hpos, hneg⟩ := sigma02_sep_varAlph_quadBinom_nonfree_promised K
  refine IsSigma02Hard.of_manyOneReducible ⟨red, hred, fun c => ?_⟩
    finCodeDomain_sigma02_complete.2
  constructor
  · intro hc; exact (hpos c hc).2
  · intro hrat
    by_contra hc
    exact (hneg c hc).2 (isAlgebraicSeries_of_isRationalSeries hrat)

theorem sigma02_complete_algHilbert_varAlph_quadBinom
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    IsSigma02Complete (AlgHilbertQuadBinomPred K) := by
  refine ⟨algHilbert_quadBinom_isSigma02 K, ?_⟩
  obtain ⟨red, hred, _, hpos, hneg⟩ := sigma02_sep_varAlph_quadBinom_nonfree_promised K
  refine IsSigma02Hard.of_manyOneReducible ⟨red, hred, fun c => ?_⟩
    finCodeDomain_sigma02_complete.2
  constructor
  · intro hc; exact isAlgebraicSeries_of_isRationalSeries (hpos c hc).2
  · intro halg
    by_contra hc
    exact (hneg c hc).2 halg

private def quadToHomogVarAlph (K : Type*) [CommRing K] (x : QuadBinomInput) :
    HomogVarAlphInput K :=
  ⟨(x.1.1, x.1.2.map (RawPoly.mapCoeff (Int.cast : ℤ → K))), by
    intro g hg
    rw [List.mem_map] at hg
    rcases hg with ⟨g₀, hg₀, rfl⟩
    have hg0 := x.2 g₀ hg₀
    rcases hg0 with ⟨u, hu, rfl⟩ | ⟨x₁, y₁, x₂, y₂, hx₁, hy₁, hx₂, hy₂, rfl⟩
    · refine ⟨⟨1, fun t ht => ?_⟩, fun t ht a ha => ?_⟩
      · simp only [RawPoly.mapCoeff, List.mem_map, List.mem_singleton] at ht
        rcases ht with ⟨s, rfl, rfl⟩; rfl
      · simp only [RawPoly.mapCoeff, List.mem_map, List.mem_singleton] at ht
        rcases ht with ⟨s, rfl, rfl⟩
        simp only [List.mem_singleton] at ha; subst ha; exact hu
    · refine ⟨⟨2, fun t ht => ?_⟩, fun t ht a ha => ?_⟩
      · simp only [RawPoly.mapCoeff, List.mem_map] at ht
        rcases ht with ⟨s, hs, rfl⟩
        rcases List.mem_cons.mp hs with rfl | hs
        · rfl
        · rw [List.mem_singleton.mp hs]; rfl
      · simp only [RawPoly.mapCoeff, List.mem_map] at ht
        rcases ht with ⟨s, hs, rfl⟩
        rcases List.mem_cons.mp hs with rfl | hs
        · rcases List.mem_cons.mp ha with rfl | ha
          · exact hx₁
          · rw [List.mem_singleton.mp ha]; exact hy₁
        · rw [List.mem_singleton.mp hs] at ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact hx₂
          · rw [List.mem_singleton.mp ha]; exact hy₂⟩

private lemma computable_quadToHomogVarAlph
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    Computable (quadToHomogVarAlph K) := by
  have hval : Primrec (fun x : QuadBinomInput => x.1) := Primrec.subtypeVal
  have hencVal : Computable (fun x : QuadBinomInput => x.1) := hval.to_comp
  have hcast : Computable (RawPoly.mapCoeff (A := ℕ) (Int.cast : ℤ → K)) := by
    have hraw : Computable (fun g : RawPoly ℕ ℤ =>
        List.map (fun t : List ℕ × ℤ => (t.1, (t.2 : K))) g) :=
      (computable_list_map
        (fun q : RawPoly ℕ ℤ × (List ℕ × ℤ) => (q.2.1, (q.2.2 : K)))
        Computable.id
        (Computable.pair (Computable.fst.comp Computable.snd)
          ((EffectiveField.computable_intCast K).comp (Computable.snd.comp Computable.snd)))).of_eq
        fun _ => rfl
    exact hraw.of_eq fun g => by simp [RawPoly.mapCoeff]
  have hY : Computable (fun x : QuadBinomInput =>
      x.1.2.map (RawPoly.mapCoeff (Int.cast : ℤ → K))) :=
    (computable_list_map (fun q : QuadBinomInput × RawPoly ℕ ℤ => RawPoly.mapCoeff Int.cast q.2)
      (Computable.snd.comp hencVal) (hcast.comp Computable.snd)).of_eq fun _ => rfl
  have hvars_pred : PrimrecRel (fun (g : RawPoly ℕ K) (n : ℕ) => ∀ t ∈ g, ∀ x ∈ t.1, x < n) :=
    PrimrecRel.forall_mem_list <|
      (PrimrecRel.forall_mem_list Primrec.nat_lt).comp
        (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hcomb : PrimrecRel (fun (g : RawPoly ℕ K) (n : ℕ) =>
      IsSyntacticHomog g ∧ ∀ t ∈ g, ∀ x ∈ t.1, x < n) :=
    PrimrecPred.and (primrecPred_isSyntacticHomog.comp Primrec.fst) hvars_pred
  have hpred : PrimrecPred (fun p : ℕ × RawPolyList ℕ K =>
      ∀ g ∈ p.2, IsSyntacticHomog g ∧ ∀ t ∈ g, ∀ x ∈ t.1, x < p.1) :=
    (PrimrecRel.forall_mem_list hcomb).comp Primrec.snd Primrec.fst
  exact Computable.subtype_mk hpred (Computable.pair (Computable.fst.comp hencVal) hY)

private lemma adjoinHomogVarAlph_quadToHomogVarAlph
    (K : Type*) [CommRing K] (x : QuadBinomInput) :
    adjoinHomogVarAlph (quadToHomogVarAlph K x) = adjoinQuadBinom K x := by
  dsimp only [adjoinHomogVarAlph, quadToHomogVarAlph, adjoinQuadBinom]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨g, ⟨g₀, hg₀, rfl⟩, rfl⟩
    exact ⟨g₀, hg₀, rfl⟩
  · rintro ⟨g₀, hg₀, rfl⟩
    exact ⟨RawPoly.mapCoeff Int.cast g₀, ⟨g₀, hg₀, rfl⟩, rfl⟩

theorem sigma02_complete_fp_varAlph_homog
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    IsSigma02Complete (FPVarAlphHomogPred K) := by
  refine ⟨fp_varAlph_homog_isSigma02 K, ?_⟩
  refine IsSigma02Hard.of_manyOneReducible ⟨quadToHomogVarAlph K,
    computable_quadToHomogVarAlph K, fun x => ?_⟩
    (sigma02_complete_fp_varAlph_quadBinom K).2
  change IsFinitelyPresentedAlg K ↥(adjoinQuadBinom K x) ↔
    IsFinitelyPresentedAlg K ↥(adjoinHomogVarAlph (quadToHomogVarAlph K x))
  rw [adjoinHomogVarAlph_quadToHomogVarAlph]
  exact Iff.rfl

theorem sigma02_complete_ratHilbert_varAlph_homog
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    IsSigma02Complete (fun x : HomogVarAlphInput K =>
      IsRationalSeries (hilbertSeries (adjoinHomogVarAlph x))) := by
  refine ⟨ratHilbert_varAlph_homog_isSigma02 K, ?_⟩
  refine IsSigma02Hard.of_manyOneReducible ⟨quadToHomogVarAlph K,
    computable_quadToHomogVarAlph K, fun x => ?_⟩
    (sigma02_complete_ratHilbert_varAlph_quadBinom K).2
  change IsRationalSeries (hilbertSeries (adjoinQuadBinom K x)) ↔
    IsRationalSeries (hilbertSeries (adjoinHomogVarAlph (quadToHomogVarAlph K x)))
  rw [adjoinHomogVarAlph_quadToHomogVarAlph]
  exact Iff.rfl

theorem sigma02_complete_algHilbert_varAlph_homog
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    IsSigma02Complete (fun x : HomogVarAlphInput K =>
      IsAlgebraicSeries (hilbertSeries (adjoinHomogVarAlph x))) := by
  refine ⟨algHilbert_varAlph_homog_isSigma02 K, ?_⟩
  refine IsSigma02Hard.of_manyOneReducible ⟨quadToHomogVarAlph K,
    computable_quadToHomogVarAlph K, fun x => ?_⟩
    (sigma02_complete_algHilbert_varAlph_quadBinom K).2
  change IsAlgebraicSeries (hilbertSeries (adjoinQuadBinom K x)) ↔
    IsAlgebraicSeries (hilbertSeries (adjoinHomogVarAlph (quadToHomogVarAlph K x)))
  rw [adjoinHomogVarAlph_quadToHomogVarAlph]
  exact Iff.rfl

theorem sigma02_complete_fp_two_letter_homog
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    IsSigma02Complete (FPTwoLetterHomogPred K) := by
  refine ⟨fp_homog_isSigma02 K, ?_⟩
  obtain ⟨red, hred, _, hiff⟩ := sigma02_hard_fp_two_letter_homog_nonfree_promised K
  exact IsSigma02Hard.of_manyOneReducible ⟨red, hred, hiff⟩ finCodeDomain_sigma02_complete.2

theorem sigma02_complete_ratHilbert_two_letter_homog
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    IsSigma02Complete (RatHilbertTwoLetterHomogPred K) := by
  refine ⟨ratHilbert_two_letter_homog_isSigma02 K, ?_⟩
  obtain ⟨red, hred, _, hpos, hneg⟩ := sigma02_sep_two_letter_homog_nonfree_promised K
  refine IsSigma02Hard.of_manyOneReducible ⟨red, hred, fun c => ?_⟩
    finCodeDomain_sigma02_complete.2
  constructor
  · intro hc; exact (hpos c hc).2
  · intro hrat
    by_contra hc
    exact (hneg c hc).2 (isAlgebraicSeries_of_isRationalSeries hrat)

theorem sigma02_complete_algHilbert_two_letter_homog
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    IsSigma02Complete (AlgHilbertTwoLetterHomogPred K) := by
  refine ⟨algHilbert_two_letter_homog_isSigma02 K, ?_⟩
  obtain ⟨red, hred, _, hpos, hneg⟩ := sigma02_sep_two_letter_homog_nonfree_promised K
  refine IsSigma02Hard.of_manyOneReducible ⟨red, hred, fun c => ?_⟩
    finCodeDomain_sigma02_complete.2
  constructor
  · intro hc; exact isAlgebraicSeries_of_isRationalSeries (hpos c hc).2
  · intro halg
    by_contra hc
    exact (hneg c hc).2 halg

theorem full_theorem_two_bounded_deg_infinite
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] [Infinite K] :
    ∃ d : ℕ,
      IsSigma02Complete (FPBoundedDegHomogPred K d) ∧
      IsSigma02Complete (RatHilbertBoundedDegHomogPred K d) ∧
      IsSigma02Complete (AlgHilbertBoundedDegHomogPred K d) ∧
      ∃ red : Nat.Partrec.Code → HomogBoundedDegInput K d, Computable red ∧
        (∀ c, ¬ FreeTwoLetterPred K (red c).1) ∧
        (∀ c, FinCodeDomain c →
          FPBoundedDegHomogPred K d (red c) ∧
          IsRationalSeries (hilbertSeries (adjoinRawPolyList (red c).1))) ∧
        (∀ c, ¬ FinCodeDomain c →
          ¬ FPBoundedDegHomogPred K d (red c) ∧
          ¬ IsAlgebraicSeries (hilbertSeries (adjoinRawPolyList (red c).1))) := by
  obtain ⟨d, red, hred, hnf, hpos, hneg⟩ := sigma02_sep_bounded_deg_infinite_nonfree_promised K
  have hfp_hard : IsSigma02Hard (FPBoundedDegHomogPred K d) := by
    refine IsSigma02Hard.of_manyOneReducible ⟨red, hred, fun c => ?_⟩
      finCodeDomain_sigma02_complete.2
    exact ⟨fun hc => (hpos c hc).1, fun hfp => by by_contra hc; exact (hneg c hc).1 hfp⟩
  have hrat_hard : IsSigma02Hard (RatHilbertBoundedDegHomogPred K d) := by
    refine IsSigma02Hard.of_manyOneReducible ⟨red, hred, fun c => ?_⟩
      finCodeDomain_sigma02_complete.2
    constructor
    · intro hc; exact (hpos c hc).2
    · intro hrat; by_contra hc; exact (hneg c hc).2 (isAlgebraicSeries_of_isRationalSeries hrat)
  have halg_hard : IsSigma02Hard (AlgHilbertBoundedDegHomogPred K d) := by
    refine IsSigma02Hard.of_manyOneReducible ⟨red, hred, fun c => ?_⟩
      finCodeDomain_sigma02_complete.2
    constructor
    · intro hc; exact isAlgebraicSeries_of_isRationalSeries (hpos c hc).2
    · intro halg; by_contra hc; exact (hneg c hc).2 halg
  exact ⟨d, ⟨fp_bounded_deg_homog_isSigma02 K d, hfp_hard⟩,
    ⟨ratHilbert_bounded_deg_homog_isSigma02 K d, hrat_hard⟩,
    ⟨algHilbert_bounded_deg_homog_isSigma02 K d, halg_hard⟩,
    red, hred, hnf, hpos, hneg⟩

theorem sigma02_complete_fp_bounded_deg_infinite
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] [Infinite K] :
    ∃ d : ℕ, IsSigma02Complete (FPBoundedDegHomogPred K d) :=
  let ⟨d, hfp, _⟩ := full_theorem_two_bounded_deg_infinite K; ⟨d, hfp⟩

theorem sigma02_complete_ratHilbert_bounded_deg_infinite
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] [Infinite K] :
    ∃ d : ℕ, IsSigma02Complete (RatHilbertBoundedDegHomogPred K d) :=
  let ⟨d, _, hrat, _⟩ := full_theorem_two_bounded_deg_infinite K; ⟨d, hrat⟩

theorem sigma02_complete_algHilbert_bounded_deg_infinite
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] [Infinite K] :
    ∃ d : ℕ, IsSigma02Complete (AlgHilbertBoundedDegHomogPred K d) :=
  let ⟨d, _, _, halg, _⟩ := full_theorem_two_bounded_deg_infinite K; ⟨d, halg⟩

theorem full_theorem_two_uniform_finExt (p : ℕ) [Fact p.Prime] :
    ∃ d : ℕ,
      IsSigma02Complete (FPFinExtHomogBoundedDegPred p d) ∧
      IsSigma02Complete (RatHilbertFinExtHomogBoundedDegPred p d) ∧
      IsSigma02Complete (AlgHilbertFinExtHomogBoundedDegPred p d) ∧
      ∃ red : Nat.Partrec.Code → HomogBoundedFinExtInput p d, Computable red ∧
        (∀ c, ValidFinExtPoly (red c).1.1) ∧
        (∀ c, ¬ FreeFinExtBoundedDegPred p d ⟨(red c).1, fun g hg t ht => ((red c).2 g hg).2 t ht⟩) ∧
        (∀ c, FinCodeDomain c →
          FPFinExtHomogBoundedDegPred p d (red c) ∧
          RatHilbertFinExtHomogBoundedDegPred p d (red c)) ∧
        (∀ c, ¬ FinCodeDomain c →
          ¬ FPFinExtHomogBoundedDegPred p d (red c) ∧
          ¬ AlgHilbertFinExtHomogBoundedDegPred p d (red c)) := by
  obtain ⟨d, red, hred, hval, hnf, hpos, hneg⟩ := sigma02_sep_uniform_finExt_nonfree_promised p
  have hpos' : ∀ c, FinCodeDomain c →
      FPFinExtHomogBoundedDegPred p d (red c) ∧ RatHilbertFinExtHomogBoundedDegPred p d (red c) := by
    intro c hc
    obtain ⟨hfp, hratFn⟩ := hpos c hc
    exact ⟨hfp, hfp.1, hratFn hfp.1⟩
  have hneg' : ∀ c, ¬ FinCodeDomain c →
      ¬ FPFinExtHomogBoundedDegPred p d (red c) ∧ ¬ AlgHilbertFinExtHomogBoundedDegPred p d (red c) := by
    intro c hc
    obtain ⟨hnfp, halgFn⟩ := hneg c hc
    refine ⟨hnfp, ?_⟩
    rintro ⟨hval, halg⟩
    exact halgFn hval halg
  have hfp_hard : IsSigma02Hard (FPFinExtHomogBoundedDegPred p d) := by
    refine IsSigma02Hard.of_manyOneReducible ⟨red, hred, fun c => ?_⟩
      finCodeDomain_sigma02_complete.2
    exact ⟨fun hc => (hpos' c hc).1, fun hfp => by by_contra hc; exact (hneg' c hc).1 hfp⟩
  have hrat_hard : IsSigma02Hard (RatHilbertFinExtHomogBoundedDegPred p d) := by
    refine IsSigma02Hard.of_manyOneReducible ⟨red, hred, fun c => ?_⟩
      finCodeDomain_sigma02_complete.2
    constructor
    · intro hc; exact (hpos' c hc).2
    · rintro ⟨hval, hrat⟩
      by_contra hc
      exact (hneg' c hc).2 ⟨hval, isAlgebraicSeries_of_isRationalSeries hrat⟩
  have halg_hard : IsSigma02Hard (AlgHilbertFinExtHomogBoundedDegPred p d) := by
    refine IsSigma02Hard.of_manyOneReducible ⟨red, hred, fun c => ?_⟩
      finCodeDomain_sigma02_complete.2
    constructor
    · intro hc
      obtain ⟨hval, hrat⟩ := (hpos' c hc).2
      exact ⟨hval, isAlgebraicSeries_of_isRationalSeries hrat⟩
    · intro halg
      by_contra hc
      exact (hneg' c hc).2 halg
  exact ⟨d, ⟨fp_uniform_finExt_homog_isSigma02 p d, hfp_hard⟩,
    ⟨ratHilbert_uniform_finExt_homog_isSigma02 p d, hrat_hard⟩,
    ⟨algHilbert_uniform_finExt_homog_isSigma02 p d, halg_hard⟩,
    red, hred, hval, hnf, hpos', hneg'⟩

theorem sigma02_complete_fp_uniform_finExt (p : ℕ) [Fact p.Prime] :
    ∃ d : ℕ, IsSigma02Complete (FPFinExtHomogBoundedDegPred p d) :=
  let ⟨d, hfp, _⟩ := full_theorem_two_uniform_finExt p; ⟨d, hfp⟩

theorem sigma02_complete_ratHilbert_uniform_finExt (p : ℕ) [Fact p.Prime] :
    ∃ d : ℕ, IsSigma02Complete (RatHilbertFinExtHomogBoundedDegPred p d) :=
  let ⟨d, _, hrat, _⟩ := full_theorem_two_uniform_finExt p; ⟨d, hrat⟩

theorem sigma02_complete_algHilbert_uniform_finExt (p : ℕ) [Fact p.Prime] :
    ∃ d : ℕ, IsSigma02Complete (AlgHilbertFinExtHomogBoundedDegPred p d) :=
  let ⟨d, _, _, halg, _⟩ := full_theorem_two_uniform_finExt p; ⟨d, halg⟩

end TheoremTwoCompleteness

/-! ### 3. Proposition 6: Paths with One Marker and Binary Cubic Specialization (§6) -/

section OneMarkerPathsEndpoints

private lemma mkOneMarkerDecomp_invariants {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    (W : Submodule K (FreeAlgebra K (X ⊕ Unit)))
    (hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X)
    (lam : W →ₗ[K] K) :
    let D := mkOneMarkerDecomp W hW lam
    D.a = Module.finrank K (W ⊓ leftMarkerSpace K X : Submodule K _) ∧
    D.b = Module.finrank K (W ⊓ rightMarkerSpace K X : Submodule K _) ∧
    D.q = Module.finrank K W ∧
    D.m = Module.finrank K W -
      Module.finrank K (W ⊓ leftMarkerSpace K X : Submodule K _) -
      Module.finrank K (W ⊓ rightMarkerSpace K X : Submodule K _) := by
  intro D
  have ha : D.a = Module.finrank K (W ⊓ leftMarkerSpace K X : Submodule K _) := rfl
  have hb : D.b = Module.finrank K (W ⊓ rightMarkerSpace K X : Submodule K _) := rfl
  have hq : D.q = Module.finrank K W := rfl
  have hsum := D.hsum_dim
  refine ⟨ha, hb, hq, ?_⟩
  omega

/-- Proposition 6 (One-marker presentations, §6): direct statement on `(W, hW, lam)` in terms
    of `a = dim(W ∩ Vz)`, `b = dim(W ∩ zV)`, `q = dim W`, `m = q - a - b`, bundling abstract
    freeness (`K`-algebra, ring, and finite-basis), finite presentability, minimal defining
    relations (`a * b * m^k` in weight `k + 3` for any basis `bW` of `W`), and the exact
    ambient-filtered Hilbert series identity `H_R(t)⁻¹ = 1 - s t - q t² + a b t³ / (1 - m t)`. -/
theorem prop6_oneMarker_presentations.{u, v, w} {K : Type u} {X : Type v}
    [Field K] [Fintype X] [DecidableEq X]
    (W : Submodule K (FreeAlgebra K (X ⊕ Unit)))
    (hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X)
    (lam : W →ₗ[K] K) :
    let R := oneMarkerSubalgebra W lam
    let s := Fintype.card X
    let a := Module.finrank K (W ⊓ leftMarkerSpace K X : Submodule K _)
    let b := Module.finrank K (W ⊓ rightMarkerSpace K X : Submodule K _)
    let q := Module.finrank K W
    let m := q - a - b
    (IsFreeAlgSubalgebra.{u, v, w} R ↔ a * b = 0) ∧
    (IsFreeRingSubalgebra.{u, v, w} R ↔ a * b = 0) ∧
    (IsFreeFinAlgSubalgebra R ↔ a * b = 0) ∧
    (IsFinitelyPresentedAlg K R ↔ a * b = 0 ∨ m = 0) ∧
    (∀ (bW : Module.Basis (Fin q) K W),
      Function.Surjective (oneMarkerDisplayedEval W lam bW) ∧
      ∃ coreRel : (Fin a × List (Fin m) × Fin b) → FreeAlgebra K (X ⊕ Fin q),
        Function.Injective coreRel ∧
        TwoSidedIdeal.ker (oneMarkerDisplayedEval W lam bW).toRingHom =
          TwoSidedIdeal.span (Set.range coreRel) ∧
        (∀ α seq β, wtDeg (wtA 1) (coreRel (α, seq, β)) = seq.length + 3) ∧
        (∀ c, gradeProj inrCount 1 (coreRel c) = coreRel c) ∧
        (lam = 0 → ∀ α seq β,
          wtPart (wtA 1) (seq.length + 3) (coreRel (α, seq, β)) = coreRel (α, seq, β)) ∧
        (∀ k : ℕ, Nat.card { c : Fin a × List (Fin m) × Fin b | c.2.1.length = k } =
          a * b * m ^ k) ∧
        Nonempty ((oneMarkerDisplayedJ W lam bW ⧸ oneMarkerDisplayedBimod W lam bW) ≃ₗ[K]
          ((Fin a × List (Fin m) × Fin b) →₀ K)) ∧
        (∀ G : Finset (FreeAlgebra K (X ⊕ Fin q)),
          TwoSidedIdeal.ker (oneMarkerDisplayedEval W lam bW).toRingHom = TwoSidedIdeal.span ↑G →
            (m = 0 → a * b ≤ G.card) ∧ ¬ (0 < a * b ∧ 0 < m)) ∧
        (∀ G : Set (FreeAlgebra K (X ⊕ Fin q)),
          TwoSidedIdeal.ker (oneMarkerDisplayedEval W lam bW).toRingHom = TwoSidedIdeal.span G →
            (m = 0 → G.Finite → a * b ≤ G.ncard) ∧
              (0 < a * b → 0 < m → G.Infinite))) ∧
    (filteredHilbertSeries R *
      (1 - (s : PowerSeries ℚ) * PowerSeries.X - (q : PowerSeries ℚ) * PowerSeries.X ^ 2 +
        ((a * b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ 3 *
          PowerSeries.mk (fun k => (m : ℚ) ^ k)) = 1) ∧
    (filteredHilbertSeries R *
      ((1 - (s : PowerSeries ℚ) * PowerSeries.X - (q : PowerSeries ℚ) * PowerSeries.X ^ 2) *
          (1 - (m : PowerSeries ℚ) * PowerSeries.X) +
        ((a * b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ 3) =
      1 - (m : PowerSeries ℚ) * PowerSeries.X) := by
  let D := mkOneMarkerDecomp W hW lam
  obtain ⟨ha, hb, hq, hm⟩ := mkOneMarkerDecomp_invariants W hW lam
  have hfreeAlg := oneMarker_isFreeAlg_iff.{u, v, w} D
  have hfreeRing := oneMarker_isFreeRing_iff.{u, v, w} D
  have hfreeFin := oneMarker_isFree_iff D
  have hfp := oneMarker_isFinitelyPresented_iff D
  have hhs := oneMarker_filteredHilbertSeries D
  dsimp only
  rw [← hm, ← ha, ← hb, ← hq]
  refine ⟨hfreeAlg, hfreeRing, hfreeFin, hfp, ?_, hhs.1, hhs.2⟩
  intro bW
  exact ⟨oneMarkerDisplayedEval_surjective W lam bW, oneMarker_minimal_presentation D bW⟩

/-- Binary cubic prefix-code specialization of Proposition 6 (`s = 2`, `x₁ ↦ xx`, `x₂ ↦ xy`,
    `z ↦ y`, §6): direct statement on `(W, hW, lam)` yielding binary degree-`≤ 3` inputs with
    the same freeness/FP criteria, minimal defining family of `(2, 3)`-weight `2 k + 5`, and
    ambient-filtered Hilbert series `H_R(t)⁻¹ = 1 - 2 t² - q t³ + a b t⁵ / (1 - m t²)`. -/
theorem prop6_binaryCubic_specialization.{u, w} {K : Type u} [Field K]
    (W : Submodule K (FreeAlgebra K (Fin 2 ⊕ Unit)))
    (hW : W ≤ leftMarkerSpace K (Fin 2) ⊔ rightMarkerSpace K (Fin 2))
    (lam : W →ₗ[K] K) :
    let R_bin := Subalgebra.map (binaryCubicEmbed K) (oneMarkerSubalgebra W lam)
    let a := Module.finrank K (W ⊓ leftMarkerSpace K (Fin 2) : Submodule K _)
    let b := Module.finrank K (W ⊓ rightMarkerSpace K (Fin 2) : Submodule K _)
    let q := Module.finrank K W
    let m := q - a - b
    Function.Injective (binaryCubicEmbed K) ∧
    (∀ x : Fin 2, polyDeg (binaryCubicEmbed K (FreeAlgebra.ι K (Sum.inl x))) ≤ 3) ∧
    (∀ y : W, polyDeg (binaryCubicEmbed K (y.1 + lam y • markerZ K (Fin 2))) ≤ 3) ∧
    (IsFreeAlgSubalgebra.{u, 0, w} R_bin ↔ a * b = 0) ∧
    (IsFreeRingSubalgebra.{u, 0, w} R_bin ↔ a * b = 0) ∧
    (IsFreeFinAlgSubalgebra R_bin ↔ a * b = 0) ∧
    (IsFinitelyPresentedAlg K R_bin ↔ a * b = 0 ∨ m = 0) ∧
    (∀ (bW : Module.Basis (Fin q) K W),
      Function.Surjective (binaryCubicDisplayedEval W lam bW) ∧
      ∃ coreRel : (Fin a × List (Fin m) × Fin b) → FreeAlgebra K (Fin 2 ⊕ Fin q),
        Function.Injective coreRel ∧
        TwoSidedIdeal.ker (binaryCubicDisplayedEval W lam bW).toRingHom =
          TwoSidedIdeal.span (Set.range coreRel) ∧
        (∀ α seq β, wtDeg (wtA 2) (coreRel (α, seq, β)) = 2 * seq.length + 5) ∧
        (∀ c, gradeProj inrCount 1 (coreRel c) = coreRel c) ∧
        (lam = 0 → ∀ α seq β,
          wtPart (wtA 2) (2 * seq.length + 5) (coreRel (α, seq, β)) = coreRel (α, seq, β)) ∧
        (∀ k : ℕ, Nat.card { c : Fin a × List (Fin m) × Fin b | c.2.1.length = k } =
          a * b * m ^ k) ∧
        Nonempty ((oneMarkerDisplayedJ W lam bW ⧸ oneMarkerDisplayedBimod W lam bW) ≃ₗ[K]
          ((Fin a × List (Fin m) × Fin b) →₀ K)) ∧
        (∀ G : Finset (FreeAlgebra K (Fin 2 ⊕ Fin q)),
          TwoSidedIdeal.ker (binaryCubicDisplayedEval W lam bW).toRingHom = TwoSidedIdeal.span ↑G →
            (m = 0 → a * b ≤ G.card) ∧ ¬ (0 < a * b ∧ 0 < m)) ∧
        (∀ G : Set (FreeAlgebra K (Fin 2 ⊕ Fin q)),
          TwoSidedIdeal.ker (binaryCubicDisplayedEval W lam bW).toRingHom = TwoSidedIdeal.span G →
            (m = 0 → G.Finite → a * b ≤ G.ncard) ∧
              (0 < a * b → 0 < m → G.Infinite))) ∧
    (filteredHilbertSeries R_bin *
      (1 - 2 * PowerSeries.X ^ 2 - (q : PowerSeries ℚ) * PowerSeries.X ^ 3 +
        ((a * b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ 5 *
          PowerSeries.mk (fun k => if k % 2 = 0 then (m : ℚ) ^ (k / 2) else 0)) = 1) ∧
    (filteredHilbertSeries R_bin *
      ((1 - 2 * PowerSeries.X ^ 2 - (q : PowerSeries ℚ) * PowerSeries.X ^ 3) *
          (1 - (m : PowerSeries ℚ) * PowerSeries.X ^ 2) +
        ((a * b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ 5) =
      1 - (m : PowerSeries ℚ) * PowerSeries.X ^ 2) := by
  let D := mkOneMarkerDecomp W hW lam
  obtain ⟨ha, hb, hq, hm⟩ := mkOneMarkerDecomp_invariants W hW lam
  have hdeg := binaryCubic_mem_polyDeg_le_three hW lam
  have hfreeAlg := binaryCubic_isFreeAlg_iff.{u, w} D
  have hfreeRing := binaryCubic_isFreeRing_iff.{u, w} D
  have hfreeFin := binaryCubic_isFree_iff D
  have hfp := binaryCubic_isFinitelyPresented_iff D
  have hhs := binaryCubic_filteredHilbertSeries D
  dsimp only
  rw [← hm, ← ha, ← hb, ← hq]
  refine ⟨binaryCubicEmbed_injective K, hdeg.1, hdeg.2.1, hfreeAlg, hfreeRing, hfreeFin, hfp, ?_,
    hhs.1, hhs.2⟩
  intro bW
  exact ⟨binaryCubicDisplayedEval_surjective W lam bW, binaryCubic_minimal_presentation D bW⟩

end OneMarkerPathsEndpoints

/-! ### 4. Revised Full Manuscript Bundling Corollaries (§1, §5, Theorem 2) -/

section RevisedManuscriptCorollaries

/-- §1 remark: over any effective field `K`, abstract freeness on two letters is decidable at
    every degree bound `d ≤ 2`; over any infinite effective field `K`, there is an undecidable
    degree bound `d ≥ 3` (so the least undecidable degree on `K⟨a, b⟩` is at least `3`). -/
theorem least_undecidable_degree_ge_three
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    (∀ d ≤ 2, ComputablePred (FreeBoundedDegPred K d)) ∧
    (Infinite K → ∃ d : ℕ, 3 ≤ d ∧ ¬ ComputablePred (FreeBoundedDegPred K d)) := by
  have hle2 : ∀ d ≤ 2, ComputablePred (FreeBoundedDegPred K d) := by
    intro d hd
    let emb : BoundedDegInput K d → BoundedDegInput K 2 :=
      fun Y => ⟨Y.1, fun g hg t ht => le_trans (Y.2 g hg t ht) hd⟩
    have hEmbed : Computable emb := by
      have hval : Computable (fun Y : BoundedDegInput K d => Y.1) := by
        have h : Computable (fun Y : BoundedDegInput K d =>
            (Encodable.decode₂ (α := RawPolyList (Fin 2) K) (Encodable.encode Y)).getD []) :=
          Computable.option_getD (Primrec.decode₂.to_comp.comp Computable.encode) (Computable.const [])
        refine h.of_eq fun Y => ?_
        change (Encodable.decode₂ (α := RawPolyList (Fin 2) K) (Encodable.encode Y.1)).getD [] = Y.1
        simp [Encodable.decode₂_encode]
      rw [← @Computable.encode_iff _ (BoundedDegInput K 2)]
      exact (Computable.encode.comp hval).of_eq fun _ => rfl
    rcases decidable_deg_two_two_letter K with ⟨hdec, hcomp⟩
    exact ⟨Classical.decPred _, (hcomp.comp hEmbed).of_eq fun Y => by
      dsimp only [Function.comp_apply, emb, FreeBoundedDegPred]
      exact decide_eq_decide.mpr Iff.rfl⟩
  refine ⟨hle2, fun hInf => ?_⟩
  let _ : Infinite K := hInf
  obtain ⟨d, hund⟩ := undecidable_bounded_deg_of_infinite K
  refine ⟨d, ?_, hund⟩
  by_contra hlt
  exact hund (hle2 d (by omega))

/-- §5 Corollary: `Π⁰₁`-completeness of abstract freeness on general homogeneous variable-alphabet
    inputs `HomogVarAlphInput K`. -/
theorem pi01_complete_free_varAlph_homog
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    IsPi01Complete (fun x : HomogVarAlphInput K => IsFreeFinAlgSubalgebra (adjoinHomogVarAlph x)) := by
  refine ⟨free_varAlph_homog_isPi01 K, ?_⟩
  have hval : Computable (fun x : QuadBinomCodim12Input => x.1) := by
    have h : Computable (fun x : QuadBinomCodim12Input =>
        (Encodable.decode₂ (α := ℕ × RawPolyList ℕ ℤ) (Encodable.encode x)).getD (0, [])) :=
      Computable.option_getD (Primrec.decode₂.to_comp.comp Computable.encode) (Computable.const _)
    have h1 : Computable (fun x : QuadBinomCodim12Input => (x.1 : QuadBinomInput).1) :=
      h.of_eq fun x => by
        change (Encodable.decode₂ (α := ℕ × RawPolyList ℕ ℤ) (Encodable.encode x.1.1)).getD (0, []) = x.1.1
        simp [Encodable.decode₂_encode]
    rw [← @Computable.encode_iff _ QuadBinomInput]
    exact (Computable.encode.comp h1).of_eq fun _ => rfl
  have hred : (fun x : QuadBinomCodim12Input => IsFreeFinAlgSubalgebra (adjoinQuadBinom K x.1)) ≤₀
      (fun y : HomogVarAlphInput K => IsFreeFinAlgSubalgebra (adjoinHomogVarAlph y)) := by
    refine ⟨fun x => quadToHomogVarAlph K x.1, (computable_quadToHomogVarAlph K).comp hval, fun x => ?_⟩
    dsimp only
    rw [adjoinHomogVarAlph_quadToHomogVarAlph K x.1]
    exact Iff.rfl
  intro β _ Q hQ
  exact ManyOneReducible.trans (pi01_hard_free_varAlph_quadBinom_codim12 K Q hQ) hred

/-- Homogeneous variable-alphabet inputs of degree at most `d` over `K`. -/
def HomogVarAlphBoundedDegInput (K : Type*) (d : ℕ) :=
  { p : ℕ × RawPolyList ℕ K //
    ∀ g ∈ p.2, IsSyntacticHomog g ∧ (∀ t ∈ g, (∀ x ∈ t.1, x < p.1) ∧ t.1.length ≤ d) }

instance instPrimcodableHomogVarAlphBoundedDegInput (K : Type*) [Primcodable K] (d : ℕ) :
    Primcodable (HomogVarAlphBoundedDegInput K d) := by
  unfold HomogVarAlphBoundedDegInput
  have hvars_pred : PrimrecRel (fun (g : RawPoly ℕ K) (n : ℕ) => ∀ t ∈ g, ∀ x ∈ t.1, x < n) :=
    PrimrecRel.forall_mem_list <|
      (PrimrecRel.forall_mem_list Primrec.nat_lt).comp
        (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hdeg_pred : PrimrecPred (fun g : RawPoly ℕ K => ∀ t ∈ g, t.1.length ≤ d) :=
    PrimrecPred.forall_mem_list <|
      Primrec.nat_le.comp (Primrec.list_length.comp Primrec.fst) (Primrec.const d)
  have hcomb : PrimrecRel (fun (g : RawPoly ℕ K) (n : ℕ) =>
      IsSyntacticHomog g ∧ ∀ t ∈ g, (∀ x ∈ t.1, x < n) ∧ t.1.length ≤ d) := by
    have h1 := PrimrecPred.and (primrecPred_isSyntacticHomog.comp Primrec.fst)
      (PrimrecPred.and hvars_pred (hdeg_pred.comp Primrec.fst))
    refine h1.of_eq fun p => ?_
    simp [forall_and]
  exact Primcodable.subtype <|
    (PrimrecRel.forall_mem_list hcomb).comp Primrec.snd Primrec.fst

noncomputable def adjoinHomogVarAlphBoundedDeg {K : Type*} [CommRing K] {d : ℕ}
    (x : HomogVarAlphBoundedDegInput K d) : Subalgebra K (FreeAlgebra K (Fin x.1.1)) :=
  Algebra.adjoin K ((evalRawPolyFin x.1.1) '' { g | g ∈ x.1.2 })

private def homogVarAlphBoundedDegToHomog {K : Type*} {d : ℕ}
    (x : HomogVarAlphBoundedDegInput K d) : HomogVarAlphInput K :=
  ⟨x.1, fun g hg => ⟨(x.2 g hg).1, fun t ht => ((x.2 g hg).2 t ht).1⟩⟩

private lemma computable_homogVarAlphBoundedDegToHomog (K : Type) [Primcodable K] (d : ℕ) :
    Computable (homogVarAlphBoundedDegToHomog (K := K) (d := d)) := by
  have hval : Computable (fun x : HomogVarAlphBoundedDegInput K d => x.1) := by
    have h : Computable (fun x : HomogVarAlphBoundedDegInput K d =>
        (Encodable.decode₂ (α := ℕ × RawPolyList ℕ K) (Encodable.encode x)).getD (0, [])) :=
      Computable.option_getD (Primrec.decode₂.to_comp.comp Computable.encode) (Computable.const _)
    refine h.of_eq fun x => ?_
    change (Encodable.decode₂ (α := ℕ × RawPolyList ℕ K) (Encodable.encode x.1)).getD (0, []) = x.1
    simp [Encodable.decode₂_encode]
  rw [← @Computable.encode_iff _ (HomogVarAlphInput K)]
  exact (Computable.encode.comp hval).of_eq fun _ => rfl

private def quadToHomogVarAlphDeg2 (K : Type*) [CommRing K] (x : QuadBinomInput) :
    HomogVarAlphBoundedDegInput K 2 :=
  ⟨(quadToHomogVarAlph K x).1, by
    intro g hg
    refine ⟨(quadToHomogVarAlph K x).2 g hg |>.1, fun t ht => ⟨((quadToHomogVarAlph K x).2 g hg).2 t ht, ?_⟩⟩
    dsimp only [quadToHomogVarAlph] at hg
    rw [List.mem_map] at hg
    rcases hg with ⟨g₀, hg₀, rfl⟩
    rcases x.2 g₀ hg₀ with ⟨a, _, rfl⟩ | ⟨a, b, c, d, _, _, _, _, rfl⟩
    · simp only [RawPoly.mapCoeff, List.map_cons, List.map_nil, List.mem_singleton] at ht
      subst ht; simp
    · simp only [RawPoly.mapCoeff, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> simp⟩

private lemma computable_quadToHomogVarAlphDeg2
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    Computable (quadToHomogVarAlphDeg2 K) := by
  have h1 := computable_quadToHomogVarAlph K
  have hval : Computable (fun y : HomogVarAlphInput K => y.1) := by
    have h : Computable (fun y : HomogVarAlphInput K =>
        (Encodable.decode₂ (α := ℕ × RawPolyList ℕ K) (Encodable.encode y)).getD (0, [])) :=
      Computable.option_getD (Primrec.decode₂.to_comp.comp Computable.encode) (Computable.const _)
    refine h.of_eq fun y => ?_
    change (Encodable.decode₂ (α := ℕ × RawPolyList ℕ K) (Encodable.encode y.1)).getD (0, []) = y.1
    simp [Encodable.decode₂_encode]
  rw [← @Computable.encode_iff _ (HomogVarAlphBoundedDegInput K 2)]
  exact (Computable.encode.comp (hval.comp h1)).of_eq fun _ => rfl

/-- Theorem 2 (Regime 1, exact degree `≤ 2` homogeneous variable-alphabet inputs):
    finite presentability, rational Hilbert series, and algebraic Hilbert series are each
    `Σ⁰₂`-complete over any effective field `K`. -/
theorem sigma02_complete_fp_varAlph_homog_deg2
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    IsSigma02Complete (fun x : HomogVarAlphBoundedDegInput K 2 =>
      IsFinitelyPresentedAlg K (adjoinHomogVarAlphBoundedDeg x)) := by
  constructor
  · obtain ⟨R, ⟨_, hRc⟩, hiff⟩ := fp_varAlph_homog_isSigma02 K
    refine ⟨fun x a b => R (homogVarAlphBoundedDegToHomog x) a b, ?_, fun x => ?_⟩
    · have hmap : Computable (fun p : HomogVarAlphBoundedDegInput K 2 × ℕ × ℕ =>
          (homogVarAlphBoundedDegToHomog p.1, p.2)) :=
        Computable.pair ((computable_homogVarAlphBoundedDegToHomog K 2).comp Computable.fst)
          Computable.snd
      exact ⟨Classical.decPred _, (hRc.comp hmap).of_eq fun p =>
        decide_eq_decide.mpr Iff.rfl⟩
    · exact hiff (homogVarAlphBoundedDegToHomog x)
  · refine IsSigma02Hard.of_manyOneReducible ⟨quadToHomogVarAlphDeg2 K,
      computable_quadToHomogVarAlphDeg2 K, fun x => ?_⟩
      (sigma02_complete_fp_varAlph_quadBinom K).2
    change IsFinitelyPresentedAlg K (adjoinQuadBinom K x) ↔
      IsFinitelyPresentedAlg K (adjoinHomogVarAlph (quadToHomogVarAlph K x))
    rw [adjoinHomogVarAlph_quadToHomogVarAlph]
    exact Iff.rfl

theorem sigma02_complete_ratHilbert_varAlph_homog_deg2
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    IsSigma02Complete (fun x : HomogVarAlphBoundedDegInput K 2 =>
      IsRationalSeries (hilbertSeries (adjoinHomogVarAlphBoundedDeg x))) := by
  constructor
  · obtain ⟨R, ⟨_, hRc⟩, hiff⟩ := ratHilbert_varAlph_homog_isSigma02 K
    refine ⟨fun x a b => R (homogVarAlphBoundedDegToHomog x) a b, ?_, fun x => ?_⟩
    · have hmap : Computable (fun p : HomogVarAlphBoundedDegInput K 2 × ℕ × ℕ =>
          (homogVarAlphBoundedDegToHomog p.1, p.2)) :=
        Computable.pair ((computable_homogVarAlphBoundedDegToHomog K 2).comp Computable.fst)
          Computable.snd
      exact ⟨Classical.decPred _, (hRc.comp hmap).of_eq fun p =>
        decide_eq_decide.mpr Iff.rfl⟩
    · exact hiff (homogVarAlphBoundedDegToHomog x)
  · refine IsSigma02Hard.of_manyOneReducible ⟨quadToHomogVarAlphDeg2 K,
      computable_quadToHomogVarAlphDeg2 K, fun x => ?_⟩
      (sigma02_complete_ratHilbert_varAlph_quadBinom K).2
    change IsRationalSeries (hilbertSeries (adjoinQuadBinom K x)) ↔
      IsRationalSeries (hilbertSeries (adjoinHomogVarAlph (quadToHomogVarAlph K x)))
    rw [adjoinHomogVarAlph_quadToHomogVarAlph]
    exact Iff.rfl

theorem sigma02_complete_algHilbert_varAlph_homog_deg2
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    IsSigma02Complete (fun x : HomogVarAlphBoundedDegInput K 2 =>
      IsAlgebraicSeries (hilbertSeries (adjoinHomogVarAlphBoundedDeg x))) := by
  constructor
  · obtain ⟨R, ⟨_, hRc⟩, hiff⟩ := algHilbert_varAlph_homog_isSigma02 K
    refine ⟨fun x a b => R (homogVarAlphBoundedDegToHomog x) a b, ?_, fun x => ?_⟩
    · have hmap : Computable (fun p : HomogVarAlphBoundedDegInput K 2 × ℕ × ℕ =>
          (homogVarAlphBoundedDegToHomog p.1, p.2)) :=
        Computable.pair ((computable_homogVarAlphBoundedDegToHomog K 2).comp Computable.fst)
          Computable.snd
      exact ⟨Classical.decPred _, (hRc.comp hmap).of_eq fun p =>
        decide_eq_decide.mpr Iff.rfl⟩
    · exact hiff (homogVarAlphBoundedDegToHomog x)
  · refine IsSigma02Hard.of_manyOneReducible ⟨quadToHomogVarAlphDeg2 K,
      computable_quadToHomogVarAlphDeg2 K, fun x => ?_⟩
      (sigma02_complete_algHilbert_varAlph_quadBinom K).2
    change IsAlgebraicSeries (hilbertSeries (adjoinQuadBinom K x)) ↔
      IsAlgebraicSeries (hilbertSeries (adjoinHomogVarAlph (quadToHomogVarAlph K x)))
    rw [adjoinHomogVarAlph_quadToHomogVarAlph]
    exact Iff.rfl

end RevisedManuscriptCorollaries

end DecidingAbstractFreenessFull
