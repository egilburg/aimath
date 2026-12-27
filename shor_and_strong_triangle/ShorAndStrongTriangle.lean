module

public import ShorAndStrongTriangle.BayonetWitnesses
public import ShorAndStrongTriangle.CyclicTiling
public import ShorAndStrongTriangle.BayonetCBC
public import ShorAndStrongTriangle.CommonBorder
public import ShorAndStrongTriangle.ParityCore
public import ShorAndStrongTriangle.ParityObstruction
public import ShorAndStrongTriangle.Order72Scaling
public import ShorAndStrongTriangle.Witness31
public import ShorAndStrongTriangle.Order144Lower
public import ShorAndStrongTriangle.TriangleMain
public import ShorAndStrongTriangle.Cap4Main

/-!
# `ShorAndStrongTriangle`

Complete, self-contained, pure-kernel Lean 4 formalization of every numbered result in
*Finite noncompletion of Shor's code and sharp triangle violations for complete bayonet codes*
(`shor_and_strong_triangle`):

- **Lemma 1** (`BayonetCBC.lemma_1_necessary`): every finite maximal code over a finite alphabet
  containing distinct letters `a ≠ b` contains a unique pure power `a^n` (`n > 0`), and its
  bayonet words `{a^i b a^j}` reduce modulo `n` to an `n`-CBC.
- **Lemma 2 & Cordero [Cor24, Thm 7.2]** (`CommonBorder.lemma_2_common_border`,
  `CommonBorder.cordero_multiplier_closure`): gap-join closure of an `n`-CBC admits a common
  border `(P, Q)` with rectangle partitions and visible-set tilings, and extends under trailing
  dilations coprime to `|P|` and leading dilations coprime to `|Q|`.
- **Lemma 3** (`ParityCore.lemma_3_parity`): `p = 2` parity-balance and prime-slice reduction
  for cyclic tilings `U ⊕ V = ℤ / nℤ` with even `n = 2^(q+1) * r`.
- **Theorem 4** (`ParityObstruction.theorem_4_no_cbc_completion`,
  `ParityObstruction.theorem_4_no_finite_maximal_completion`): all-order parity obstruction
  forbidding CBC and finite maximal completions whenever a code realizes two opposite odd-scaled
  differences `(d, 2d)` and `(e, 2^r e)` (`r ≥ 1`).
- **Corollary 5** (`ParityObstruction.corollary_5_shor_family`,
  `ParityObstruction.shor16_no_finite_maximal_completion`,
  `ParityObstruction.all_66_catalogue_codes_uncompletable`): noncompletion of Shor's infinite
  5-word family (`h ≥ 3`), Shor's 16-word code, and all 66 displayed Cordero catalogue codes.
- **Theorem 6** (`TriangleMain.theorem_6_below_72`, `TriangleMain.theorem_6_early_72`,
  `TriangleMain.theorem_6_excess_72`, `Order72Scaling.theorem_6_scaling`,
  `TriangleMain.theorem_6_triangle`, `TriangleMain.theorem_6_finite_maximal_order_ge_72`):
  sharp order `n = 72` for Strong Triangle violations, first violating cutoff `k = 31` with
  maximum `32`, maximum excess `2` first attained at `k = 32`, `72 * d` scaling with `≥ 34 * d`
  words through length `32 * d`, and the finite-maximal-code lower bound `n ≥ 72`.
- **Theorem 7** (`Order144Lower.theorem_7_144`, `Order144Lower.theorem_7_max_code_order_ge_144`,
  `Order144Lower.X2_max_code_order_ge_144`): exact least CBC embedding order `144` for
  Cordero's four 13-word codes `X₁, X₂, X₃, X₄`.
- **Theorem 8** (`Cap4Main.theorem_8_cap4`, `Cap4Main.theorem_8_cap4_binary`): there is no
  binary finite maximal code containing Cordero's 13-word code `X₂` with at most four
  occurrences of `b` in each codeword, at any pure `a`-order.
-/
