# I0-469

The 469-state, two-symbol Turing machine in this package
searches for a contradiction in a set theory with a rank-embedding sentence and
ordinary Dependent Choice. It starts in state 0 on a doubly infinite all-zero
tape. State 469 is the separate halt label.

The Lean Solution assembles the following conditional result for the specified
first-order theory ZFC + I₀.

- Consistency implies that the machine runs forever and that the theory cannot
  prove its nonhalting.
- Arithmetic Σ₁ soundness implies that the theory can prove neither halting
  nor nonhalting.

The theorem identifies the literal blank run with a Σ₁ trace assertion and
represents that assertion by a closed membership-language sentence in every ZF
model. The clean Linux build and the 505-declaration axiom audit passed.
NanoDa independently accepted the full proof under a 4 GiB limit. The
independent Lean default-kernel replay is deferred to Palomar.

- [Exact statement](ProofSources/Challenge.lean) and [Lean Solution](ProofSources/Solution.lean)
- [Proof outline and verification status](docs/result.md)
- [Exact table](data/zfc-i0-direct-469.tm) and [proof notes](paper/PROOF-469.md)
- [Reproduction](docs/reproduction.md) and [provenance](docs/provenance.md)

The numeric table has SHA-256
`5dc7e6c0cc4091f0f3d8b192ec56c883cd720a71351e535c734ecb03e897a9ff`.
The package also checks exact blank-tape configurations at 39,753 and 1,005,660
moves and proves halting equivalence with the rehomed unmerged S32 table.
