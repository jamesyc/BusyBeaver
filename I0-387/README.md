# I0-387

I0-387 is a 387-state binary Turing machine. The published claim is that
consistency of ZFC + I₀ implies both blank-tape nonhalting and the
unprovability of nonhalting. Arithmetic Σ₁ soundness gives unprovability in
both directions. The statement fixes a particular first-order I₀ axiom and
interprets halting in each model’s own natural numbers.

- [Published statement](formalization/Challenge.lean) and [proof](formalization/Solution.lean)
- [Source-to-physical address map](formalization/I0_387/Comparison/Mapping.lean) and
  [instruction-preservation proof](formalization/I0_387/Comparison/Verified.lean)
- [Machine table](data/I0-387.tm) and [original paper](paper/i0-387.pdf)
- [Building and checking the Lean 4.36 port](docs/reproduction.md)
- [Sources and provenance](docs/provenance.md)
- [Reusable Turing components](../Turing/README.md)
