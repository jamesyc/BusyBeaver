# Provenance

The ZF186 proof was formalized with help from ChatGPT. The Lean proof builds
on the [ZF192 development](https://github.com/jamesyc/BusyBeaver/tree/88c1fdbb/ZF192).

The negative-matrix calculus, backward equality transport, and hull
interpretation are proved over that baseline. The arithmetized calculus and
command proofs use the same Lean definition of the gate formula from
Appendix A. The command proofs apply ZF192's
transfer, copy, and comparison lemmas to checked instruction footprints in
the recovered native rows. AX decodes and checks each assembly segment and
joins their executions before checking the two gate comparisons.
The gate formula is due to Elliot Glazer. [K215 research notes](https://github.com/elliotglazer/busy-beaver/blob/ee9604abf55dcbb6b7e3bf4b4cc05a4b0b39e403/research-notes/k215-optimization/research/k-schema.txt)

The [source checker](../check.py) recovers the decoder graph
by exploring both decrement outcomes from the exact blank checkpoint. It
expands fused register instructions in address order to recover the native
program and its control correspondence. [source.json](../data/source.json)
records the recovered data. Each entry in `sites` pairs a decoder address
with its instruction, which uses physical register slots and zero-based site
indices. Operands in `native_program` use native register numbers and
zero-based native row indices. `native_to_site` maps each native row to its
decoder site after following unconditional jumps. `native_to_physical`
maps native register numbers to physical slots. Lean checks the recovered
tables, every decoder window, and the exact 86,524-step startup.

The project sources use the [repository MIT licence](../../LICENSE).
The [Foundation licence](../Vendor/FOUNDATION_LICENSE) and
[upstream provenance](../Vendor/FOUNDATION_UPSTREAM_PROVENANCE.json)
identify the vendored library.
