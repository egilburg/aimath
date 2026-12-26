# Claim map

Source report: *Analytic laws for recognizable prefix frequencies*, [public r2](https://github.com/egilburg/aimath/blob/eb0992eb84a3eb2ccb7fd224e2fc486fea9d6f81/analytic_prefix_frequency_laws/analytic_laws_for_recognizable_prefix_frequencies.pdf).

All 11 Comparator endpoints live in [Challenge.lean](../Challenge.lean) (Mathlib-only statement file) and [Solution.lean](../Solution.lean) (namespace `AnalyticPrefixFrequencyLawsPalomar`), backed by the ported `SierpinskiFormal` library (`SierpinskiFormal.lean` and 271 modules under `SierpinskiFormal/`). [Audit.lean](../Audit.lean) checks all 11 Comparator endpoints together with all 17 original `SierpinskiFormal` audit declarations (including all 8 endpoints from the r2 `ReportProof.lean` supplement), for 28 transitive axiom checks total.

Note on section numbering: in the rendered r2/r3 PDF, Section 1 is *Document status and AI disclosure*, so the numbered mathematical results appear in Sections 2–9 (Theorem 3.1 in Section 3, Lemmas 4.1–4.3 in Section 4, Proposition 5.1 and Lemma 5.2 in Section 5, Section 6.1–6.2, Lemma 7.1 in Section 7, Examples 8.1–8.3 in Section 8, and formal correspondence in Section 9).

| Report claim | Comparator endpoint (`AnalyticPrefixFrequencyLawsPalomar`) | Backing declaration (`IndependentZeroBlocks` / `Sierpinski`) | Notes |
|---|---|---|---|
| **Theorem 3.1** (clauses 1–3) & **Eq. (6)** | `exists_commonReset_source_polynomialWord_analytic_atomic_law` | `FiniteStateSource.exists_commonReset_source_polynomialWord_analytic_atomic_law` (`SourceFullAtomicLaw.lean`) | Constructs common nonempty selector marker `h` after polynomial family and before Boolean op, initial state, and positive weights `p`; rational coefficients `m ∈ [0, 1]`; real-analytic branches `D_u(p)` and full atomic law. |
| **Theorem 3.1** (clause 1) & **Eq. (1)** | `source_atomicLaw_pathwise` | `FiniteStateSource.source_atomicLaw_pathwise` (`SourceScalarWordAtomicLaw.lean`) | Actual emitted source-path prefix frequency (empty prefix included) converges a.s. and in `L¹` to `D_U(p)`; no stationary-start or irreducibility hypothesis. |
| **Theorem 3.1** (simultaneous finite family) | `source_atomic_family_simultaneous` | `FiniteStateSource.source_atomic_family_simultaneous` (`SourceFullAtomicLaw.lean`) | One full-measure selector-path event per fixed positive source law `p` simultaneously over any finite family of observations and starting states. |
| **Theorem 3.1** (clause 2) & **Eq. (4)** weights | `sourceInitialGapWeight_properties` | `FiniteStateSource.sourceInitialGapWeight_probability`, `sourceInitialGapWeight_pos`, `hasSum_sourceInitialGapWeight`, `analyticAt_sourceInitialGapWeight` (`SourceInitialGapWeights.lean`) | Initial block-gap weights `w_u(p) = q_p P_p(u)` equal `ℙ_p(U = u)`, are strictly positive, sum to `1`, and are real analytic on `𝒫`. |
| **Theorem 3.1** (clause 4) joint vector law | `source_joint_initialBlockGap_law` | `joint_initialBlockGap_law` (`BlockGapExpectation.lean`) | Vector version of Eq. (4) for any finite family of branch functions on the shared initial block gap. |
| **Theorem 3.1** (clause 4) & **Eq. (12)** analyticity | `analyticAt_sourceBlockMixedMoment` | `FiniteStateSource.analyticAt_sourceBlockMixedMoment` (`SourceAtomicAnalytic.lean`) | Every finite mixed moment `M_k(p)` is real analytic on `𝒫`. |
| **Theorem 3.1** (clause 4) & **Eq. (12)** integral | `sourceBlockMixedMoment_eq_integral` | `FiniteStateSource.sourceBlockMixedMoment_eq_integral` (`SourceAtomicAnalytic.lean`) | Identifies `M_k(p)` with the actual path-measure integral `𝔼_p[∏_j D_{U,j}(p)^{k_j}]`. |
| **Theorem 3.1** (clause 5) & **Eq. (5)** joint holomorphy | `analyticAt_sourceComplexExpTransform` | `FiniteStateSource.analyticAt_sourceComplexExpTransform` (`SourceAtomicTransform.lean`) | Joint local holomorphy of `H(z, t)` near `(complexify p, t)` for every positive real `p` and every complex `t ∈ ℂ^J`. |
| **Theorem 3.1** (clause 5) & **Eq. (5)** entireness | `sourceComplexExpTransform_entire` | `FiniteStateSource.sourceComplexExpTransform_entire` (`SourceAtomicTransform.lean`) | At fixed positive real `p`, `t ↦ H(p, t)` is entire on `ℂ^J`. |
| **Theorem 3.1** (clause 5) & **Eq. (5)** integral | `sourceComplexExpTransform_eq_integral` | `FiniteStateSource.sourceComplexExpTransform_eq_integral` (`SourceAtomicTransform.lean`) | Identifies `H(p, t)` with the actual path-measure exponential integral `𝔼_p[exp(∑_j t_j D_{U,j}(p))]`. |
| **Section 6.2** exact selector coupling | `source_selector_coupling_exact` | `FiniteStateSource.integral_pathPrefix` (`FiniteStateSourceProbability.lean`) | Proves that integrating any `F : A* → ℝ` along the selector-driven prefix agrees with the exact edge-recursive finite-state source expectation under `π_p`. |

Supporting library theorems verified inside `SierpinskiFormal/` (and checked in `Audit.lean` where listed):
- **Lemma 4.1** (faithful Artinian embedding): `NoetherianArtinianEmbedding.exists_faithfulArtinianTarget`, `MatrixFamilyArtinianRealization`.
- **Lemma 4.2** (common finite-length compression): `FiniteLengthCompression.exists_minLengthWord`, `ModuleBlockAtomicLaw.exists_commonReset_moduleBoolean_atomic_law`.
- **Lemma 4.3** (parameter-independent rational stable return means & translation invariance): `ModuleTranslatedReturnMean.exists_rational_forall_translated_moduleBooleanCentralReturnCesaro`, `ResetOneBoundaryMean.exists_explicit_postReset_branch`. (As noted in Section 9, the narrative empirical-measure proof route is written exposition; the formal development proves the same rational translated means via weakly almost periodic / stable-group invariant barycenters.)
- **Proposition 5.1** (one-marker law): `ModuleOneMarkerAtomicLaw.exists_module_oneMarker_atomic_law` (audited in `Audit.lean`).
- **Lemma 5.2** (finite-prefix conditional-expectation identification): `ConditionalLimitIdentification.conditional_limit_identification`, `pathwise_limit_of_conditional_averages`, `IIDResetAtomicLaw.iid_frequency_limit_eq_initialGap`.
- **Lemma 7.1** (uniform Banach-valued word series): `Sierpinski.analyticAt_banachWordSeries` (audited in `Audit.lean`), `UniformBlockBranchAnalytic.analyticAt_uniformBlockBranch`.

Unformalized scope:
- Section 8 examples (Examples 8.1, 8.2, 8.3) and outer-mixture tail truncation remarks are written arguments accompanying the core theorem and are not separately kernel-certified.
- Section 2 external literature comparisons and novelty discussion are bibliographic context rather than formal theorem claims.
