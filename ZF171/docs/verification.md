# Verification record

## The claims that were checked

The compiled four-root Solution proves `ZF171.halts_iff_refutation`, `ZF171.nonhalting`, `ZF171.unprovable_halting_sentence`, and `ZF171.two_sided_independence`. Its witness for both unprovability directions is the explicit closed first-order set-theory formula `ZF171.Logic.H171`. The default build checks the first-order PA equivalence and the proof compiler as well. [Solution](../formalization/Solution.lean) · [Final fixed-sentence theorem](../formalization/ZF171/Calibration/Independence.lean)

## Current verification

The standalone export passed the full check on Linux arm64 with Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). Under a 4 GiB memory limit with swap disabled, peak memory was 2.31 GiB. The proof and packed-table builds completed 3,796 and 1,163 jobs. All 29 axiom records matched. The independent Python replay reached its checkpoints at 7,358 and 72,604 transitions. The Lean printer completed successfully and produced the same digest for all 2,626 decoder sites.

Lean 4.36.0 Comparator checked the Challenge and Solution exports from that build using the project configuration. It matched all four statements, checked the permitted axioms, and successfully replayed the Solution in Lean’s default kernel under Bubblewrap. Replay took 403 seconds and peaked at 1.77 GiB under the same 4 GiB limit with swap disabled. The Solution export SHA-256 was `047a400ef508b46d959ae5a48a366d1352b3c9029c292859037c5b3d90a67f82`.

## Original-layout verification

The following results describe the original ZF171 package before the move to `formalization/`.

| Check | Observed result |
| --- | --- |
| Lean and pinned dependencies | Lean 4.36.0. The root-level ZF171 default build completed successfully with 3,550 jobs. Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` is pinned in the Lake manifest. |
| Public surface | The statement generator reproduces Challenge byte for byte. The 790-line, 38,100-byte Challenge imports two Mathlib modules. Four deliberate statement-only holes correspond to four proved Solution roots. |
| Palomar source scanner | The official template scanner accepted all 530 project Lean files. The longest local file has 6,235 physical lines. The Challenge is within the 1,000-line and 100-KiB hard limits and exceeds the preferred 300-line and 32-KiB sizes. |
| Proof audit | The 29 selected declarations, including the main theorem, were audited with Lean. The only axioms reported are `propext`, `Classical.choice`, and `Quot.sound`. [Complete audit](axioms.txt) |
| Formalization metadata | The v0.4 schema validator accepted the YAML. The schema is pinned for the audit at revision `99c678e569c7c4c0772db297c5ddd5e4c9b6322e` of mathlib-initiative/formalization.yaml. |
| Raw table | All 342 input entries agree with the literal Lean table and the generated appendix. All 171 state rows were also checked against the rendered PDF. [Table check](../scripts/check_table.py) · [Paper](../paper/zf171.pdf) |
| Decoder | All 2,626 sites were decoded. The graph digest is `96224e55f1efbdd3d573ab12b9042b5ad5423ed256726906188047c45099bac9`. The graph extracted from the Lean program has the same digest. [Decoder audit](../scripts/audit_decoder.py) |
| Dependence on consistency | The negative theorem uses its explicit consistency input in the proof for the Craig theory. The positive theorem uses the standard cumulative hierarchy. Arithmetic Σ₁-soundness implies consistency in the standalone syntax. [Proof](../formalization/ZF171/Calibration/Independence.lean) · [Soundness lemma](../../Turing/Theory/ZF/Consistency.lean) |

### Kernel comparison

Lean 4.36.0 Comparator matched all four declarations using the project configuration. Challenge and Solution were exported from the local build. Comparator checked the exports on Linux and replayed the Solution in Lean's default kernel under Bubblewrap.

## The machine-specific evidence

The first certified register frame is reached after 7,358 physical transitions at state 106, head −8, with 64 marks. Register initialization then takes 205 register instructions. At step 72,604 the physical replay reaches the enumerator, with 197 marked cells, trial counter 2, and all other registers zero. The replay checks the entire tape at both checkpoints. [Lean boot](../formalization/ZF171/Verification/Boot.lean) · [Physical replay](../scripts/audit_decoder.py)

The decoder audit replays all 2,626 sites directly from the literal ZF171 table. Its ordered instruction and successor graph agrees with the graph printed by the compiled Lean definitions. The formal machine simulation proves both directions of the calibration for arbitrary finite runs. [Register and decoder audit](../scripts/audit_decoder.py) · [Arithmetic calibration](../formalization/ZF171/Internal/PAEquivalence.lean)

## Proof-code translation

The calibrated seven-head proof system and O’Rear's Hilbert checker use different syntax codes. In each model of PA the new proof translates the old calculus's heads and unpointed hull gate into natural deductions over O’Rear’s well-founded stage interpretation. The induction bound is taken from the coded source trace. The comparison therefore includes internally finite proofs of nonstandard length. `checker_comparison` applies arithmetic completeness to give an object-language PA derivation. `negative_of_consistent` uses this result in the formal second-incompleteness argument. [Hull](../formalization/ZF171/Calibration/Hull.lean) · [Accepted heads](../formalization/ZF171/Calibration/CompactAxioms.lean) · [Trace iteration](../formalization/ZF171/Calibration/TraceInduction.lean) · [Gödel argument](../formalization/ZF171/Logic/CraigCalibration.lean)
