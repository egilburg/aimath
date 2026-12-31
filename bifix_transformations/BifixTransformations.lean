module

public import BifixTransformations.Defs
public import BifixTransformations.Basics
public import BifixTransformations.Inverse
public import BifixTransformations.SingleMove
public import BifixTransformations.Generation
public import BifixTransformations.Examples

@[expose] public section

set_option autoImplicit false

/-!
# Bifix transformations in recurrent languages

Root module re-exporting all definitions, structural lemmas, the exact inverse move,
the Single-Move Theorem (including the uniformly recurrent degree-preservation
characterization), the Generation Theorem, the computable target-only algorithm,
the Fibonacci and periodic examples, and both counterexamples.
-/
