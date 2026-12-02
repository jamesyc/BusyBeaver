# Proof and provenance

The ZF180 proof was formalized with help from ChatGPT. It adapts the register
simulation and negative-matrix calculus from ZF186, which builds on ZF192.
[ZF186 development](https://github.com/jamesyc/BusyBeaver/tree/cad4a97993a9fdcb1ea5d3bd7aaaa2cdf472367f/ZF186) · [ZF192 development](https://github.com/jamesyc/BusyBeaver/tree/88c1fdbb/ZF192)

The negative-matrix gate is due to Elliot Glazer. [K215 research notes](https://github.com/elliotglazer/busy-beaver/blob/ee9604abf55dcbb6b7e3bf4b4cc05a4b0b39e403/research-notes/k215-optimization/research/k-schema.txt)

R. Gutin and E. Glazer's Full NF notes informed the search for a smaller
machine. Their construction reassociates the source tree, fuses register
instructions with continuation jumps, and reorders the physical register
blocks. A shorter decoder guard lets two checking states share one state.
The two read branches of state 0 serve blank initialization and normal
computation. [Full NF: 164 states](https://github.com/wlad-svennik/notes/tree/604f0f54fd564de283a92776e3c874ed9b529f9c/nf-bb164)

## Literal run and register semantics

The literal table has 360 rows and a single transition to the halt label,
`177 0 0 L 180`. Its SHA-256 is
`1d4d03fbb00ec2bac804a673be7d6d70ab2469ef21ced1fbee59aa38cb11d329`.
[Literal table](../data/zf180.tm)

After 62,736 steps the tape is at decoder site 21 with the head at
absolute cell −22 in control 179. The frame has a 45-cell window,
111 padding ones, value 3 in physical slot 0, and zeros in the other
eight registers. The right-exterior ones are at head-relative offsets
9, 13, and 16 through 21.

The source checker recovers 3,387 decoder sites by exploring both outcomes of
every conditional decrement from the blank checkpoint. Direct expansion
gives 4,366 rows. The checker packs the four comparison blocks into their
shared ten-row layout and places the dispatch and restore test at the
compiler's native address. This generates the 4,363-row program used in
Lean. The field `sites` uses physical slots and zero-based decoder indices, and
`native_program` uses native register numbers and zero-based native row
indices. The map `native_to_site` follows unconditional jumps to the
corresponding decoder site, and `native_to_physical` records the register
permutation `[5,6,2,7,1,8,0,3,4]`. Lean checks the blank replay, every
decoder window, the native alignment, and the selector and arithmetic rows.
[Source checker](../check.py) · [Recovered data](../data/source.json)

Native row 28 increments physical slot 8, which is
native register 5. When the residual pointer is
zero, the scheduler copies the candidate into that register and the
counter restoration register. On exit, the unpair countdown sees zero
and the following transfer makes the copy the new residual pointer.
The command tag stays zero. A fresh candidate numbered \(n\) therefore
increments the candidate counter and executes a Shift followed by the
word with residual pointer \(n\). A fetch with a positive residual
pointer goes through the restore loop's test at native row 32. Register
8 is zero at dispatch, so the test proceeds to unpairing with the same
candidate, residual value, and store.

The Shift halt test, the two axiom-command gates, and the modus ponens
test use the same comparison routine. It decrements both operands in
pairs. If one runs out first, it drains register 8 and then register 7.
Lean proves the equality and inequality exits and the cleared registers
with a shared induction in arithmetic.

## From register histories to ZF independence

In the standard naturals, the extra Shift preserves the same sound
store invariant as any Shift. A halting Shift detects that one of the
two checked formula registers contains code 1, which denotes
self-membership and is false in every model of ZF. First-order
completeness supplies a ZF model under consistency.

For the other direction, work in an arbitrary model of PA. Each fresh
candidate prepends one Shift to its residual word. A refutation in the
coded calculus compiles to a residual word that halts from every store.
If the prepended Shift succeeds, the compiled suffix starts on its
output store. If it signals a halt, that prefix already witnesses
halting. This gives an internally coded native history, including when
its length is nonstandard, and the tape simulation turns it into a
literal history.

The calibrated arithmetic theory has a Δ₁ axiom predicate, extends
\(I\Sigma_1\) deductively, and contains the arithmetic theorems whose
interpretations are provable in ZF. An internally coded refutation of
this theory yields a refutation in the coded calculus. The resulting
implication from an internal refutation to literal halting gives,
inside ZF, an implication from nonhalting to consistency of the calibrated
theory. A ZF proof of nonhalting would thus give a proof of that theory's
consistency in the theory itself, which Gödel's second incompleteness
theorem excludes under ZF consistency. The literal halting sentence has
an arithmetic Σ₁ presentation, so arithmetic Σ₁-soundness also excludes a
ZF proof of halting.

## Sources and licences

The project uses the [repository MIT licence](../../LICENSE). The bundled Foundation
source is the same as in ZF186. Its [licence](../Vendor/FOUNDATION_LICENSE)
and [upstream provenance](../Vendor/FOUNDATION_UPSTREAM_PROVENANCE.json)
are retained. The [copy inventory](../provenance/FOUNDATION_FROM_PA196.json)
and [patch inventory](../provenance/FOUNDATION_PATCHES.json) record
the lineage through the PA196 snapshot. Mathlib and its dependencies
are pinned in the [Lake manifest](../lake-manifest.json).
