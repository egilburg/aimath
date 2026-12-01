# Published reports

Each entry covers the current public edition, its main result, and its mathematical significance at the scope proved in the report. See [release history](RELEASES.txt) for earlier editions and the edition packages for verification details.

<!-- Update the matching entry when a public edition changes. Use the live edition tag and keep historical revisions in RELEASES.txt. -->

## Word probabilities and symbolic dynamics

### Analytic laws for recognizable prefix frequencies

For Boolean combinations of polynomial zero tests on recognizable word functions, the report determines the limiting frequency along chronological prefixes of a finite-state source from an almost surely finite initial boundary on a selector realization of the source. On a fixed positive transition support, the resulting random limit has an analytic mixture description, with joint moments and exponential transforms. This supplies a pathwise law for possibly nonregular algebraic events alongside earlier probability-Cesàro density results for rational languages. [PDF](https://github.com/egilburg/aimath/blob/analytic_prefix_frequency_laws-r2/analytic_prefix_frequency_laws/analytic_laws_for_recognizable_prefix_frequencies.pdf) · [Edition r2](https://github.com/egilburg/aimath/tree/analytic_prefix_frequency_laws-r2/analytic_prefix_frequency_laws) · [Earlier density theorem](https://arxiv.org/abs/2504.16708v2)

### Sharp Finite Markov Order in Intrinsic Sofic Dimension

A stationary finite-alphabet process of real Hankel dimension $n$ has Markov order at most $n(n-1)/2$ whenever its order is finite. Rational stationary examples attain the bound in every dimension $n\ge 2$ when the alphabet may grow. This replaces the exponential horizon in Béal, Jugé, Mairesse and Perrin’s finite-order test for sofic measures with an exact quadratic threshold, using a stochastic realization of Trahtman’s deterministic pair-chain construction for sharpness. [PDF](https://github.com/egilburg/aimath/blob/sofic_markov_order-r3/sofic_markov_order/sharp_finite_markov_order_in_intrinsic_sofic_dimension.pdf) · [Edition r3](https://github.com/egilburg/aimath/tree/sofic_markov_order-r3/sofic_markov_order) · [Sofic measures](https://arxiv.org/abs/2604.11212v1)

## Codes and automata

### A counterexample to the Néraud–Selmi conjecture on periodic uncompletable words

A binary prefix code of height five refutes Néraud and Selmi’s conjecture on repeated separators. Height five is minimal at delay zero over every finite alphabet with at least two letters. The revised report gives an explicit binary family for every height $k\ge88$, with an exact least repeated gap of $10k/9+O(1)$. The lower bound rules out every uniform allowance $k+C$, even if the root can be chosen. With varying gaps, $O(\log k)$ distinct gaps of length at most $2k-1$ suffice for each prescribed admissible root of a finite-delay code. At most two suffice under finite delay in both directions. Lean checks the explicit height-five example. [PDF](https://github.com/egilburg/aimath/blob/neraud_selmi_periodic_uncompletable_words-r4/neraud_selmi_periodic_uncompletable_words/neraud_selmi_periodic_uncompletable_words.pdf) · [Edition r4](https://github.com/egilburg/aimath/tree/neraud_selmi_periodic_uncompletable_words-r4/neraud_selmi_periodic_uncompletable_words) · [Original conjecture, §5.2](https://doi.org/10.1016/S0304-3975(99)00160-7)

### Completing codes in periodic shifts

Any ordinary code contained in the factor language of one periodic orbit can be completed within the orbit by adding at most one word, with an explicit length bound for finite input. This answers Béal and Perrin’s Remark 2 for irreducible sofic shifts of entropy zero. The construction preserves unique decipherability over the alphabet and extends to finite unions of periodic orbits with at most one addition per orbit. [PDF](https://github.com/egilburg/aimath/blob/completing_codes_in_periodic_shifts-r3/completing_codes_in_periodic_shifts/completing_codes_in_periodic_shifts.pdf) · [Edition r3](https://github.com/egilburg/aimath/tree/completing_codes_in_periodic_shifts-r3/completing_codes_in_periodic_shifts)

### Bounded nondense factorizations of maximal codes

The report answers both parts of Reutenauer’s 1985 question under the formal-series interpretation. Binary nondense maximal codes give counterexamples to the unrestricted assertion, even with complex coefficients. For regular maximal codes, the report constructs integral rational factors whose coefficients are bounded and whose supports are nondense on both sides. The regular-case theorem strengthens the earlier rational-factor construction of Lavallée, Reutenauer, Retakh and Perrin by imposing both controls simultaneously. [PDF](https://github.com/egilburg/aimath/blob/bounded_rational_code_factors-r2/bounded_rational_code_factors/bounded_rational_code_factors.pdf) · [Edition r2](https://github.com/egilburg/aimath/tree/bounded_rational_code_factors-r2/bounded_rational_code_factors)

### Finite noncompletion of Shor’s code and sharp triangle violations for complete bayonet codes

Five words of Shor’s code already rule out finite maximal completion at every pure-letter order, even after enlarging the alphabet. A related parity test excludes 66 specified catalogue examples. The report also refutes Cordero’s strong triangle conjecture for complete bayonet codes, identifies 72 as the least violating order, and determines 144 as the least embedding order for four specified seeds. These results settle the Shor example and locate the exact failure threshold for the triangle bound in the complete-bayonet class. [PDF](https://github.com/egilburg/aimath/blob/shor_and_strong_triangle-r2/shor_and_strong_triangle/shor_and_strong_triangle.pdf) · [Edition r2](https://github.com/egilburg/aimath/tree/shor_and_strong_triangle-r2/shor_and_strong_triangle)

### The Complexity of Finite Maximal Code Inclusion

For variable alphabets, deciding finite maximal code inclusion is NP-hard with unrestricted output, even for input words of length at most 30. It is NP-complete under any fixed output word-length cap of 61 or greater. Over a binary alphabet, the no-increase version is NP-complete on inputs whose longest word is at most 15 times the base-two logarithm of the dictionary size. Both results cover ordinary inclusion and inclusion requiring a positive factorization. The fixed-cap theorem shows that the hardness persists even with uniformly short completion words. [PDF](https://github.com/egilburg/aimath/blob/complexity_of_finite_maximal_code_inclusion-r4/complexity_of_finite_maximal_code_inclusion/complexity_of_finite_maximal_code_inclusion.pdf) · [Edition r4](https://github.com/egilburg/aimath/tree/complexity_of_finite_maximal_code_inclusion-r4/complexity_of_finite_maximal_code_inclusion) · [Book problem](https://doi.org/10.1017/CBO9781139195768.017)

### Sharp order bounds and a complexity transition for finite maximal code completion

For completions with at most three occurrences of letters other than a distinguished letter $a$ in each codeword, the report proves decidability and the sharp pure-letter order bound $2H$, where $H$ is the larger of one and the longest supplied run of $a$. It classifies the singleton exceptions and gives polynomial-time reconstruction at cap two and binary NP-completeness at cap three for explicitly spelled inputs. The bound makes the search finite even when the order is unknown and reveals where the complexity changes as the cap increases. [PDF](https://github.com/egilburg/aimath/blob/sharp_cubic_code_completion-r2/sharp_cubic_code_completion/sharp_cubic_code_completion.pdf) · [Edition r2](https://github.com/egilburg/aimath/tree/sharp_cubic_code_completion-r2/sharp_cubic_code_completion)

### A binary ordered factorization with a nonfree factor

The binary free monoid admits a unique ordered factorization into five regular submonoids with a nonfree middle and four free outer factors. The example disproves the freeness conjecture in *Codes and Automata* with the minimum alphabet size and minimum number of factors. Its signed-series construction extends to all larger finite alphabets and all factor counts at least five with nontrivial factors. The report credits the parallel direct binary construction that attains the same minimum parameters. [PDF](https://github.com/egilburg/aimath/blob/binary_nonfree_monoidal_factorization-r2/binary_nonfree_monoidal_factorization/binary_nonfree_monoidal_factorization.pdf) · [Edition r2](https://github.com/egilburg/aimath/tree/binary_nonfree_monoidal_factorization-r2/binary_nonfree_monoidal_factorization)

### A binary transfer for ordered factorizations and a five-factor overlap bound

When the nonempty words in the final factor share an initial letter, the report transfers an ordered factorization over a finite alphabet to binary with the same number of factors. The lift preserves and reflects freeness and regularity. One injective morphism reflects membership in every factor, so overlap counterexamples transfer as well. The companion theorem proves that the middle factor in a five-factor product is free exactly when its overlap delay is finite, with four edges on either side sufficient. The transfer generalizes the earlier binary construction, and the delay theorem gives a uniform converse to Krob’s freeness criterion for five-factor middles. [PDF](https://github.com/egilburg/aimath/blob/binary_transfer_for_ordered_factorizations-r3/binary_transfer_for_ordered_factorizations/binary_transfer_for_ordered_factorizations.pdf) · [Edition r3](https://github.com/egilburg/aimath/tree/binary_transfer_for_ordered_factorizations-r3/binary_transfer_for_ordered_factorizations) · [Krob’s paper](https://www.numdam.org/item/ITA_1987__21_4_437_0/)

## Matrix monoids

### Minimum-Rank and Mortality Bounds for Finite Real Matrix Monoids

For a finite real matrix monoid of dimension $n$ and minimum rank $s$, the report bounds the shortest word attaining $s$ by $n2^{n-s}-n(n+1)/2+s(s-1)/2$. At rank zero the bound grows as $n2^n$. This improves the cited dimension-only bounds of Almeida and Steinberg and Kiefer and Ryzhikov for rational inputs and extends the result to real inputs. The report also gives the exact planar mortality threshold of four and a polynomial-size compressed witness. [PDF](https://github.com/egilburg/aimath/blob/mortality-r4/mortality/exponential_mortality_bound_for_finite_real_matrix_monoids.pdf) · [Edition r4](https://github.com/egilburg/aimath/tree/mortality-r4/mortality) · [Kiefer and Ryzhikov](https://arxiv.org/abs/2601.01236v2)

### Real corank-one projection monoids

For a finite real monoid generated by corank-one projections, the shortest supplied word reaching minimum rank $s$ has length exactly $d-s$ in dimension $d$. The report extends Fayers’s containment of real irreducible monoids in coordinate models from dimensions two and three to all dimensions, and gives a uniform $\mathrm{NC}^2$ algorithm for constructing an optimal word from rational generators under the finiteness promise. This gives an exact linear threshold and an efficient parallel construction for this class of minimum-rank problems. [PDF](https://github.com/egilburg/aimath/blob/real_corank_one_projection_monoids-r2/real_corank_one_projection_monoids/real_corank_one_projection_monoids.pdf) · [Edition r2](https://github.com/egilburg/aimath/tree/real_corank_one_projection_monoids-r2/real_corank_one_projection_monoids) · [Fayers’s paper](https://arxiv.org/abs/2603.28500v1)

### Exact mortality at half rank

For finite mortal matrix monoids in dimension $2r$ whose least positive rank is $r$, the report gives exact worst-case shortest zero-word lengths of $\rho(r)+3$ over the reals and $2\nu_2(r)+5$ over the complexes. At most three generators attain each bound. The real formula also holds in dimension $2r+1$ for $r\ge 2$. These thresholds connect matrix mortality to Hurwitz–Radon and Clifford bounds and exhibit a field dependence even at a fixed rank profile. [PDF](https://github.com/egilburg/aimath/blob/exact_half_rank_mortality-r2/exact_half_rank_mortality/exact_half_rank_mortality.pdf) · [Edition r2](https://github.com/egilburg/aimath/tree/exact_half_rank_mortality-r2/exact_half_rank_mortality)
