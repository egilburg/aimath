import DecidingAbstractFreenessFull
import Mathlib.Data.Nat.Size

set_option pp.funBinderTypes true
set_option pp.universes true

/-!
# Statement check for the revised full manuscript

These signatures spell out the manuscript endpoints and instantiate them on
rational and finite fields, the four-rule example, and one-marker inputs.
-/

namespace FullStatementCheck

open DecidingAbstractFreenessFull

/-- Theorem 1, with the degree promises and quantifier over the infinite field explicit. -/
theorem freeness_endpoint (K : Type) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] :
    ¬ ComputablePred (FreeTwoLetterPred K) ∧
    (ComputablePred (fun Y : RawPolyList (Fin 1) K =>
      IsFreeFinAlgSubalgebra (adjoinRawPolyList Y))) ∧
    (∀ (n : ℕ) (Y : Set (FreeAlgebra K (Fin n))), Y.Finite →
      (∀ y ∈ Y, polyDeg y ≤ 1) → IsFreeFinAlgSubalgebra (Algebra.adjoin K Y)) ∧
    (¬ ComputablePred (fun x : QuadBinomCodim12Input =>
      IsFreeFinAlgSubalgebra (adjoinQuadBinom K x.1))) ∧
    (∀ d ≤ 2, ComputablePred (FreeBoundedDegPred K d)) ∧
    (∃ dec : VarAlphInput K → Bool, Computable dec ∧
      ∀ x, HasQuadDegAndLinearCodimLeOne x.1.1 x.1.2 →
        (dec x = true ↔ IsFreeFinAlgSubalgebra (adjoinVarAlph x))) ∧
    (Infinite K → ∃ d : ℕ, 3 ≤ d ∧ ¬ ComputablePred (FreeBoundedDegPred K d)) := by
  obtain ⟨hlow, hhigh⟩ := least_undecidable_degree_ge_three K
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact undecidable_free_two_letter K
  · exact decidable_free_one_letter K
  · intro n Y hfin hdeg
    exact free_of_deg_le_one (A := Fin n) Y hfin hdeg
  · exact undecidable_free_varAlph_quadBinom_codim12 K
  · exact hlow
  · exact computable_decider_quad_codim_le_one K
  · exact hhigh

/-- Theorem 1 over the fixed field `𝔽₂`, and with the extension of `𝔽₂` supplied as input. -/
theorem fixed_and_varying_fields :
    (∀ d : ℕ, ComputablePred (FreeBoundedDegPred (ZMod 2) d)) ∧
    (∃ d : ℕ, ¬ ComputablePred (FreeFinExtBoundedDegPred 2 d)) :=
  ⟨decidable_bounded_deg_of_fintype (ZMod 2), undecidable_uniform_finExt_bounded_deg 2⟩

/-- Theorem 2 in variable alphabets through degree two, including one computable
    reduction that witnesses all three lower bounds with the nonfree promise. -/
theorem quadratic_growth_endpoint (K : Type) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] :
    IsSigma02Complete (fun x : HomogVarAlphBoundedDegInput K 2 =>
      IsFinitelyPresentedAlg K (adjoinHomogVarAlphBoundedDeg x)) ∧
    IsSigma02Complete (fun x : HomogVarAlphBoundedDegInput K 2 =>
      IsRationalSeries (hilbertSeries (adjoinHomogVarAlphBoundedDeg x))) ∧
    IsSigma02Complete (fun x : HomogVarAlphBoundedDegInput K 2 =>
      IsAlgebraicSeries (hilbertSeries (adjoinHomogVarAlphBoundedDeg x))) ∧
    (∃ red : Nat.Partrec.Code → QuadBinomInput, Computable red ∧
      (∀ c, ¬ IsFreeFinAlgSubalgebra (adjoinQuadBinom K (red c))) ∧
      (∀ c, FinCodeDomain c →
        IsFinitelyPresentedAlg K (adjoinQuadBinom K (red c)) ∧
        IsRationalSeries (hilbertSeries (adjoinQuadBinom K (red c)))) ∧
      (∀ c, ¬ FinCodeDomain c →
        ¬ IsFinitelyPresentedAlg K (adjoinQuadBinom K (red c)) ∧
        ¬ IsAlgebraicSeries (hilbertSeries (adjoinQuadBinom K (red c))))) :=
  ⟨sigma02_complete_fp_varAlph_homog_deg2 K,
    sigma02_complete_ratHilbert_varAlph_homog_deg2 K,
    sigma02_complete_algHilbert_varAlph_homog_deg2 K,
    sigma02_sep_varAlph_quadBinom_nonfree_promised K⟩

/-- Theorem 2 on two letters over `𝔽₂`, without an input degree bound. -/
theorem binary_growth_f2 :
    IsSigma02Complete (FPTwoLetterHomogPred (ZMod 2)) ∧
    IsSigma02Complete (RatHilbertTwoLetterHomogPred (ZMod 2)) ∧
    IsSigma02Complete (AlgHilbertTwoLetterHomogPred (ZMod 2)) ∧
    (∃ red : Nat.Partrec.Code → HomogTwoLetterInput (ZMod 2), Computable red ∧
      (∀ c, ¬ FreeTwoLetterPred (ZMod 2) (red c).1) ∧
      (∀ c, FinCodeDomain c →
        FPTwoLetterHomogPred (ZMod 2) (red c) ∧
        IsRationalSeries (hilbertSeries (adjoinRawPolyList (red c).1))) ∧
      (∀ c, ¬ FinCodeDomain c →
        ¬ FPTwoLetterHomogPred (ZMod 2) (red c) ∧
        ¬ IsAlgebraicSeries (hilbertSeries (adjoinRawPolyList (red c).1)))) :=
  ⟨sigma02_complete_fp_two_letter_homog (ZMod 2),
    sigma02_complete_ratHilbert_two_letter_homog (ZMod 2),
    sigma02_complete_algHilbert_two_letter_homog (ZMod 2),
    sigma02_sep_two_letter_homog_nonfree_promised (ZMod 2)⟩

/-- Theorem 2 with a common fixed degree bound over `ℚ`. -/
theorem bounded_growth_rat :
    ∃ d : ℕ,
      IsSigma02Complete (FPBoundedDegHomogPred ℚ d) ∧
      IsSigma02Complete (RatHilbertBoundedDegHomogPred ℚ d) ∧
      IsSigma02Complete (AlgHilbertBoundedDegHomogPred ℚ d) ∧
      ∃ red : Nat.Partrec.Code → HomogBoundedDegInput ℚ d, Computable red ∧
        (∀ c, ¬ FreeTwoLetterPred ℚ (red c).1) ∧
        (∀ c, FinCodeDomain c →
          FPBoundedDegHomogPred ℚ d (red c) ∧
          IsRationalSeries (hilbertSeries (adjoinRawPolyList (red c).1))) ∧
        (∀ c, ¬ FinCodeDomain c →
          ¬ FPBoundedDegHomogPred ℚ d (red c) ∧
          ¬ IsAlgebraicSeries (hilbertSeries (adjoinRawPolyList (red c).1))) :=
  full_theorem_two_bounded_deg_infinite ℚ

/-- Theorem 2 with a common fixed degree bound across varying extensions of `𝔽₂`. -/
theorem bounded_growth_varying_extensions :
    ∃ d : ℕ,
      IsSigma02Complete (FPFinExtHomogBoundedDegPred 2 d) ∧
      IsSigma02Complete (RatHilbertFinExtHomogBoundedDegPred 2 d) ∧
      IsSigma02Complete (AlgHilbertFinExtHomogBoundedDegPred 2 d) ∧
      ∃ red : Nat.Partrec.Code → HomogBoundedFinExtInput 2 d, Computable red ∧
        (∀ c, ValidFinExtPoly (red c).1.1) ∧
        (∀ c, ¬ FreeFinExtBoundedDegPred 2 d
          ⟨(red c).1, fun g hg t ht => ((red c).2 g hg).2 t ht⟩) ∧
        (∀ c, FinCodeDomain c →
          FPFinExtHomogBoundedDegPred 2 d (red c) ∧
          RatHilbertFinExtHomogBoundedDegPred 2 d (red c)) ∧
        (∀ c, ¬ FinCodeDomain c →
          ¬ FPFinExtHomogBoundedDegPred 2 d (red c) ∧
          ¬ AlgHilbertFinExtHomogBoundedDegPred 2 d (red c)) :=
  full_theorem_two_uniform_finExt 2

/-- Theorem 2's inhomogeneous two-letter degree-two decision and rationality results
    on inputs over a field of characteristic two. -/
theorem binary_quadratic_growth_f2 :
    (∃ dec : RawPolyList (Fin 2) (ZMod 2) → Bool, Computable dec ∧
      ∀ Y, (∀ p ∈ Y, polyDeg (evalRawPoly p) ≤ 2) →
        (dec Y = true ↔ IsFinitelyPresentedAlg (ZMod 2) (adjoinRawPolyList Y))) ∧
    (∀ Y : RawPolyList (Fin 2) (ZMod 2), (∀ p ∈ Y, polyDeg (evalRawPoly p) ≤ 2) →
      IsRationalSeries (filteredHilbertSeries (adjoinRawPolyList Y))) :=
  ⟨computable_decider_fp_deg_two_two_letter (ZMod 2),
    rational_filteredHilbert_deg_two_two_letter⟩

/-- In the free binary quadratic case over `ℚ`, the Hilbert-series coefficients
    count the degrees of an actual free generating list for the ambient filtration. -/
theorem binary_quadratic_free_basis_rat (Y : RawPolyList (Fin 2) ℚ)
    (hdeg : ∀ y ∈ Y, polyDeg (evalRawPoly y) ≤ 2)
    (hfree : IsFreeFinAlgSubalgebra (adjoinRawPolyList Y)) :
    let R := adjoinRawPolyList Y
    ∃ (p q : ℕ) (g : Fin (p + q) → FreeAlgebra ℚ (Fin 2)),
      Algebra.adjoin ℚ (Set.range g) = R ∧ Function.Injective (FreeAlgebra.lift ℚ g) ∧
      Nat.card {i : Fin (p + q) // polyDeg (g i) = 1} = p ∧
      Nat.card {i : Fin (p + q) // polyDeg (g i) = 2} = q ∧
      (∀ (f : FreeAlgebra ℚ (Fin (p + q))) (n : ℕ), polyDeg (FreeAlgebra.lift ℚ g f) ≤ n ↔
        ∀ w ∈ (toMA f).coeff.support, wordWeight g (FreeMonoid.toList w) ≤ n) ∧
      filteredHilbertSeries R *
        (1 - (p : PowerSeries ℚ) * PowerSeries.X - (q : PowerSeries ℚ) * PowerSeries.X ^ 2) = 1 := by
  rcases binary_quad_classification_with_free_basis Y hdeg with
    ⟨_, _, p, q, ⟨b⟩⟩ | ⟨hnfree, _⟩ | ⟨hnfree, _⟩
  · obtain ⟨hp, hq⟩ := b.generator_counts
    exact ⟨p, q, b.generators, b.adjoin_eq, b.lift_injective, hp, hq, b.filtration, b.hilbert_series⟩
  · exact (hnfree hfree).elim
  · exact (hnfree hfree).elim

/-- Proposition 3 over a concrete field and a two-dimensional weight space:
    the displayed list is free exactly when each cycle's fixed space vanishes. -/
theorem weighted_cycle_endpoint {Alph Z RuleIdx : Type}
    [Fintype Alph] [Fintype Z] [Fintype RuleIdx]
    [DecidableEq Alph] [DecidableEq Z] [DecidableEq RuleIdx]
    (W : WeightedRewriteSystem ℚ Alph Z RuleIdx 2)
    (hout : W.outdegLeOne) (hcell : W.OneCellAcyclic) :
    (IsFreeAlgSubalgebra.{0, 0, 0} W.subalgebra ↔ Function.Injective W.evalHom) ∧
    (Function.Injective W.evalHom ↔
      ∀ edges : List (List Alph × RuleIdx × List Alph), W.IsSimpleCycle edges →
        (1 - W.cycleProduct (edges.map fun e => e.2.1)).det ≠ 0) :=
  weighted_rewrite_displayed_freeBasis (by decide) W hout hcell

/-- Corollary 4 for the appendix's exact generator lists over `𝔽₂`.
    A computable measure of encoded input (such as its length) can be absorbed
    into a proposed bound on formal degrees. -/
theorem relation_degree_endpoint (len : ℕ → ℕ) (hlen : Computable len)
    (B : ℕ → ℕ) (hB : Computable B) :
    (¬ ∀ P : BinaryPCPInstance, HasBinaryPCPSolution P →
      let x := pcp12RelationInput P
      ∃ r : FreeAlgebra (ZMod 2) (Fin x.1.2.length), r ≠ 0 ∧
        polyDeg r ≤ B (len (Encodable.encode x)) ∧
        FreeAlgebra.lift (ZMod 2) (fun i : Fin x.1.2.length =>
          evalRawPolyFin x.1.1 (x.1.2[i].mapCoeff (Int.cast : ℤ → ZMod 2))) r = 0) ∧
    (¬ ∀ P : BinaryPCPInstance, HasBinaryPCPSolution P →
      let x := pcp12RelationInput P
      ∃ r : FreeAlgebra (ZMod 2) (Fin x.1.2.length), r ≠ 0 ∧
        polyDeg r ≤ B (len (Encodable.encode (encodeQuadBinomToSignedTwoLetter x))) ∧
        FreeAlgebra.lift (ZMod 2) (fun i : Fin x.1.2.length =>
          evalRawPoly (encodeRawPolyToBinary x.1.1
            (x.1.2[i].mapCoeff (Int.cast : ℤ → ZMod 2)))) r = 0) :=
  ⟨no_computable_relation_degree_bound_pcp12 (ZMod 2) (B ∘ len) (hB.comp hlen),
    no_computable_relation_degree_bound_pcp12_binary (ZMod 2) (B ∘ len) (hB.comp hlen)⟩

/-- Proposition 5 in scalar weights over `ℚ`, without a one-cell hypothesis. -/
theorem weighted_presentation_endpoint {Alph Z RuleIdx : Type}
    [Fintype Alph] [Fintype Z] [Fintype RuleIdx]
    [DecidableEq Alph] [DecidableEq Z] [DecidableEq RuleIdx]
    (W : WeightedRewriteSystem ℚ Alph Z RuleIdx 1) (hout : W.outdegLeOne) :
    (TwoSidedIdeal.ker W.evalHom.toRingHom =
      TwoSidedIdeal.span {g | ∃ c, W.IsCanonCore c ∧ g ∈ canonCoreBasisFinset W c}) ∧
    (IsFinitelyPresentedAlg ℚ W.subalgebra ↔
      Set.Finite {c : List (List Alph × RuleIdx × List Alph) |
        W.IsCoreCycle c ∧ (1 - W.cycleProduct (c.map fun e => e.2.1)).det = 0}) ∧
    hilbertSeries W.subalgebra *
      (1 - (Fintype.card Alph : PowerSeries ℚ) * PowerSeries.X -
        (Fintype.card RuleIdx : PowerSeries ℚ) * PowerSeries.X ^ 2 + coreCycleSeries W) = 1 :=
  ⟨weighted_cycle_canonical_relations W hout,
    weighted_fp_iff_finite_nonzero_cycles (by decide) W hout,
    by simpa using weighted_reciprocal_hilbertSeries (by decide) W hout⟩

/-- Proposition 5's four-rule example in characteristic two, including minimality. -/
theorem four_rule_presentation_f2 :
    let W := fourRuleSystem (ZMod 2) 1
    ¬ IsFreeAlgSubalgebra.{0, 0, 0} W.subalgebra ∧
    IsFinitelyPresentedAlg (ZMod 2) W.subalgebra ∧
    (∀ G : Finset (FreeAlgebra (ZMod 2) (Fin 2 ⊕ (Fin 4 × Fin 1))),
      TwoSidedIdeal.ker W.evalHom.toRingHom = TwoSidedIdeal.span (G : Set _) → 1 ≤ G.card) ∧
    (∃ G : Finset (FreeAlgebra (ZMod 2) (Fin 2 ⊕ (Fin 4 × Fin 1))),
      G.card = 1 ∧ TwoSidedIdeal.ker W.evalHom.toRingHom = TwoSidedIdeal.span (G : Set _)) ∧
    hilbertSeries W.subalgebra *
      (1 - 2 * PowerSeries.X - 4 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) = 1 :=
  fourRuleExample_properties (ZMod 2)

/-- The empty-context kernel vector is the corresponding core relator, and its
    image in the bimodule quotient is the unit basis vector of that path. -/
theorem core_path_coordinate {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X} {lam : W →ₗ[K] K}
    (D : OneMarkerDecomp W hW lam) (c : D.CoreIdx) :
    (D.basisJ ([], c, [])).1.1 = D.coreRel c ∧
    D.bimoduleQuotientEquiv (D.bimodQuotMk (D.basisJ ([], c, []))) = Finsupp.single c 1 := by
  constructor
  · simp only [D.basisJ_apply, OneMarkerDecomp.coreBasisEl, evalWord_nil, map_one, one_mul, mul_one]
  · simp only [D.bimoduleQuotientEquiv_mkQ, D.coreQuotMap_basisJ, evalWord_nil, map_one, mul_one]

/-- Proposition 6 for one tape letter over `ℚ`, with the filtration identity stated
    in terms of the original subspace and lift. -/
theorem one_marker_endpoint
    (W : Submodule ℚ (FreeAlgebra ℚ (Fin 1 ⊕ Unit)))
    (hW : W ≤ leftMarkerSpace ℚ (Fin 1) ⊔ rightMarkerSpace ℚ (Fin 1))
    (lam : W →ₗ[ℚ] ℚ) :
    let R := oneMarkerSubalgebra W lam
    let a := Module.finrank ℚ (W ⊓ leftMarkerSpace ℚ (Fin 1) : Submodule ℚ _)
    let b := Module.finrank ℚ (W ⊓ rightMarkerSpace ℚ (Fin 1) : Submodule ℚ _)
    let q := Module.finrank ℚ W
    let m := q - a - b
    (IsFreeAlgSubalgebra.{0, 0, 0} R ↔ a * b = 0) ∧
    (IsFinitelyPresentedAlg ℚ R ↔ a * b = 0 ∨ m = 0) ∧
    (∀ bW : Module.Basis (Fin q) ℚ W,
      ∃ rel : (Fin a × List (Fin m) × Fin b) → FreeAlgebra ℚ (Fin 1 ⊕ Fin q),
        Function.Injective rel ∧
        TwoSidedIdeal.ker (oneMarkerDisplayedEval W lam bW).toRingHom =
          TwoSidedIdeal.span (Set.range rel) ∧
        (∀ i seq j, wtDeg (wtA 1) (rel (i, seq, j)) = seq.length + 3) ∧
        (∀ k, Nat.card {c : Fin a × List (Fin m) × Fin b | c.2.1.length = k} =
          a * b * m ^ k)) ∧
    filteredHilbertSeries R *
      (1 - PowerSeries.X - (q : PowerSeries ℚ) * PowerSeries.X ^ 2 +
        ((a * b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ 3 *
          PowerSeries.mk (fun k => (m : ℚ) ^ k)) = 1 := by
  obtain ⟨hfree, _, _, hfp, hrel, hseries, _⟩ :=
    prop6_oneMarker_presentations.{0, 0, 0} W hW lam
  refine ⟨hfree, hfp, ?_, by simpa using hseries⟩
  intro bW
  obtain ⟨_, rel, hinj, hker, hweight, _, _, hcount, _⟩ := hrel bW
  exact ⟨rel, hinj, hker, hweight, hcount⟩

/-- Binary cubic code, degree bound, presentation and ambient-filtered series over `𝔽₂`. -/
theorem binary_cubic_endpoint
    (W : Submodule (ZMod 2) (FreeAlgebra (ZMod 2) (Fin 2 ⊕ Unit)))
    (hW : W ≤ leftMarkerSpace (ZMod 2) (Fin 2) ⊔ rightMarkerSpace (ZMod 2) (Fin 2))
    (lam : W →ₗ[ZMod 2] ZMod 2) :
    let R := Subalgebra.map (binaryCubicEmbed (ZMod 2)) (oneMarkerSubalgebra W lam)
    let a := Module.finrank (ZMod 2) (W ⊓ leftMarkerSpace (ZMod 2) (Fin 2) : Submodule (ZMod 2) _)
    let b := Module.finrank (ZMod 2) (W ⊓ rightMarkerSpace (ZMod 2) (Fin 2) : Submodule (ZMod 2) _)
    let q := Module.finrank (ZMod 2) W
    let m := q - a - b
    let x : FreeAlgebra (ZMod 2) (Fin 2) := FreeAlgebra.ι (ZMod 2) 0
    let y : FreeAlgebra (ZMod 2) (Fin 2) := FreeAlgebra.ι (ZMod 2) 1
    Function.Injective (binaryCubicEmbed (ZMod 2)) ∧
    binaryCubicEmbed (ZMod 2) (FreeAlgebra.ι (ZMod 2) (Sum.inl 0)) = x * x ∧
    binaryCubicEmbed (ZMod 2) (FreeAlgebra.ι (ZMod 2) (Sum.inl 1)) = x * y ∧
    binaryCubicEmbed (ZMod 2) (FreeAlgebra.ι (ZMod 2) (Sum.inr ())) = y ∧
    (∀ t : Fin 2, polyDeg (binaryCubicEmbed (ZMod 2) (FreeAlgebra.ι (ZMod 2) (Sum.inl t))) ≤ 3) ∧
    (∀ w : W, polyDeg (binaryCubicEmbed (ZMod 2) (w.1 + lam w • markerZ (ZMod 2) (Fin 2))) ≤ 3) ∧
    (IsFreeAlgSubalgebra.{0, 0, 0} R ↔ a * b = 0) ∧
    (IsFinitelyPresentedAlg (ZMod 2) R ↔ a * b = 0 ∨ m = 0) ∧
    (∀ bW : Module.Basis (Fin q) (ZMod 2) W,
      ∃ rel : (Fin a × List (Fin m) × Fin b) → FreeAlgebra (ZMod 2) (Fin 2 ⊕ Fin q),
        Function.Injective rel ∧
        TwoSidedIdeal.ker (binaryCubicDisplayedEval W lam bW).toRingHom =
          TwoSidedIdeal.span (Set.range rel) ∧
        (∀ i seq j, wtDeg (wtA 2) (rel (i, seq, j)) = 2 * seq.length + 5) ∧
        (∀ k, Nat.card {c : Fin a × List (Fin m) × Fin b | c.2.1.length = k} =
          a * b * m ^ k)) ∧
    filteredHilbertSeries R *
      ((1 - 2 * PowerSeries.X ^ 2 - (q : PowerSeries ℚ) * PowerSeries.X ^ 3) *
        (1 - (m : PowerSeries ℚ) * PowerSeries.X ^ 2) +
        ((a * b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ 5) =
      1 - (m : PowerSeries ℚ) * PowerSeries.X ^ 2 := by
  obtain ⟨hinj, hdegTape, hdegRule, hfree, _, _, hfp, hrel, _, hseries⟩ :=
    prop6_binaryCubic_specialization.{0, 0} W hW lam
  refine ⟨hinj, binaryCubicEmbed_inl_zero _, binaryCubicEmbed_inl_one _, binaryCubicEmbed_inr _,
    hdegTape, hdegRule, hfree, hfp, ?_, hseries⟩
  intro bW
  obtain ⟨_, rel, hrelInj, hker, hweight, _, _, hcount, _⟩ := hrel bW
  exact ⟨rel, hrelInj, hker, hweight, hcount⟩

/-- The two exact reductions of §3 yield free and finitely presented algebras
    precisely on unsolvable Post correspondence inputs. -/
theorem pcp12_presentation_endpoint (K : Type*) [Field K] (P : BinaryPCPInstance) :
    let Q := adjoinQuadBinom K (pcp12ToQuadBinom P)
    let R := adjoinRawPolyList ((pcp12ToSignedTwoLetter P).1.map (RawPoly.mapCoeff (Int.cast : ℤ → K)))
    (IsFreeFinAlgSubalgebra Q ↔ ¬ HasBinaryPCPSolution P) ∧
    (IsFinitelyPresentedAlg K Q ↔ ¬ HasBinaryPCPSolution P) ∧
    (IsFreeFinAlgSubalgebra R ↔ ¬ HasBinaryPCPSolution P) ∧
    (IsFinitelyPresentedAlg K R ↔ ¬ HasBinaryPCPSolution P) :=
  ⟨pcp12ToQuadBinom_free_iff K P, pcp12ToQuadBinom_fp_iff K P,
    pcp12ToSignedTwoLetter_free_iff K P, pcp12ToSignedTwoLetter_fp_iff K P⟩

open scoped Matrix

/-- The affine closing rule uses the same raw word positions across parameters.
    Its generator slot and three coefficients are given explicitly. -/
theorem affine_closing_slot (K : Type*) [Field K]
    (M : OneSidedTM (Option Unit)) (m : ℕ) :
    let indexWeight : Unit → Matrix (Fin 2) (Fin 2) K := fun _ => !![1, 1; 0, 1]
    let closingWeight : Matrix (Fin 2) (Fin 2) K := !![0, -1; 1, 2 - (m : K)]
    let closing : ClockRuleIdx M := Sum.inl ⟨(.resetRewind, .L), by simp [clockedStep]⟩
    let slot := Fintype.card (ClockAlph Unit M.Γ) +
      (Fintype.equivFin (ClockRuleIdx M × Fin 2) (closing, 1)).val
    let Y := clockAllRawPolys M 2 (1 : K) (fun r i j => -clockWeightRaw M indexWeight closingWeight r i j)
    ∃ hslot : slot < Y.length,
      Y[slot]'hslot = encodeRawPolyToBinary (clockVarCard M 2)
        [(clockPatRaw M 2 (clockLhs M closing) 1, 1),
         (clockPatRaw M 2 (clockRhs M closing) 0, 1),
         (clockPatRaw M 2 (clockRhs M closing) 1, (m : K) - 2)] := by
  intro indexWeight closingWeight closing slot Y
  let k := Fintype.equivFin (ClockRuleIdx M × Fin 2) (closing, 1)
  have hslot : slot < Y.length := by
    dsimp only [Y, slot]
    rw [clockAllRawPolys_length]
    exact Nat.add_lt_add_left k.isLt _
  have hsub : slot - Fintype.card (ClockAlph Unit M.Γ) = k.val := by
    dsimp only [slot, k]
    exact Nat.add_sub_cancel_left _ _
  refine ⟨hslot, ?_⟩
  rw [clockAllRawPolys_getElem_ge M 2 (1 : K) _ slot hslot
    (by dsimp only [slot]; omega) (hsub ▸ k.isLt)]
  have hk : (⟨slot - Fintype.card (ClockAlph Unit M.Γ), hsub ▸ k.isLt⟩ :
      Fin (Fintype.card (ClockRuleIdx M × Fin 2))) = k := Fin.ext hsub
  rw [hk]
  simp only [k, Equiv.symm_apply_apply, clockRuleRaw, List.ofFn_succ, List.ofFn_zero]
  simp [closing, clockWeightRaw, clockedWeight, closingWeight, neg_sub]

/-- The signed affine coefficient has a bit-length bound using `m + 2`
    and one bit for the sign. -/
theorem affine_coefficient_bit_length (m : ℕ) :
    Nat.size ((m : ℤ) - 2).natAbs + 1 ≤ Nat.size (m + 2) + 1 := by
  exact Nat.succ_le_succ (Nat.size_le_size (by omega))

#check @freeness_endpoint
#print axioms freeness_endpoint
#check @fixed_and_varying_fields
#print axioms fixed_and_varying_fields
#check @quadratic_growth_endpoint
#print axioms quadratic_growth_endpoint
#check @binary_growth_f2
#print axioms binary_growth_f2
#check @bounded_growth_rat
#print axioms bounded_growth_rat
#check @bounded_growth_varying_extensions
#print axioms bounded_growth_varying_extensions
#check @binary_quadratic_growth_f2
#print axioms binary_quadratic_growth_f2
#check @binary_quadratic_free_basis_rat
#print axioms binary_quadratic_free_basis_rat
#check @weighted_cycle_endpoint
#print axioms weighted_cycle_endpoint
#check @relation_degree_endpoint
#print axioms relation_degree_endpoint
#check @weighted_presentation_endpoint
#print axioms weighted_presentation_endpoint
#check @four_rule_presentation_f2
#print axioms four_rule_presentation_f2
#check @core_path_coordinate
#print axioms core_path_coordinate
#check @one_marker_endpoint
#print axioms one_marker_endpoint
#check @binary_cubic_endpoint
#print axioms binary_cubic_endpoint

#check @pcp12_presentation_endpoint
#print axioms pcp12_presentation_endpoint
#check @affine_closing_slot
#print axioms affine_closing_slot
#check @affine_coefficient_bit_length
#print axioms affine_coefficient_bit_length

end FullStatementCheck
