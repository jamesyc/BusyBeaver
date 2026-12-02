# ZF180

Let $H$ be the sentence of first-order Zermelo–Fraenkel set theory
asserting that the exact 180-working-state binary Turing machine in this
package halts from a blank tape. The formalization establishes two claims.

- If ZF is consistent, the actual blank-tape run is infinite and ZF has no
  proof of $\neg H$.
- If ZF is arithmetically Σ₁-sound, ZF proves neither $H$ nor $\neg H$.

The sentence represents the existence of a finite run on the natural
numbers *internal* to each ZF model. Arithmetic Σ₁-soundness means that
every arithmetic Σ₁ sentence whose interpretation on those naturals is
provable in ZF is true in the standard natural numbers. Both hypotheses
appear explicitly in the formal statements. The machine bounds the state
count at which the Busy Beaver halting problem has an instance
independent of ZF under these hypotheses.

- [Paper (PDF)](paper/zf180.pdf), [LaTeX source](paper/zf180.tex), and [appendix source](paper/transition-table.tex)
- [Literal transition table](data/zf180.tm)
- [Recovered register program](data/source.json)
- [Standalone Challenge](ProofSources/ZF180/Challenge.lean) and [matching Solution](ProofSources/ZF180/Solution.lean)
- [Proof and provenance](docs/provenance.md) and [reproduction](docs/reproduction.md)
- [Axiom audit](Audit.lean), [Comparator configuration](comparator.json), and [formalization metadata](formalization.yaml)
