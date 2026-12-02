# Reproducing ZF180

Run the commands below from the ZF180 directory.

## Check the machine and certificates

Use Python 3.10 or newer.

```sh
bash scripts/check.sh
```

The checker verifies the exact bytes of `data/zf180.tm` and compares
its rows with the Challenge, the Solution, and the paper appendix. It
replays the blank prefix, recovers the decoder and register program, and
compares them with the recorded data and Lean certificates. To regenerate
the concrete certificates and paper appendix, run `python3 check.py --regenerate`.
[Recovered data](../data/source.json)

## Lean build and axiom audit

Put [elan](https://github.com/leanprover/elan) on `PATH` and use the pinned
Lean 4.35.0 toolchain. A normal `lake build` builds the full Solution.
The Mathlib cache saves time on a clean build.

```sh
lake exe cache get
LEAN_NUM_THREADS=3 bash scripts/check.sh --full
```

The full check builds the Challenge and Solution and audits the compared
theorems, startup, simulation, and calibration. Lake limits each Lean
process to one worker and 1,536 MiB. The axiom auditor permits only
`propext`, `Classical.choice`, and `Quot.sound`.

## Independent replay

On Linux with Bubblewrap and user namespaces enabled, run

```sh
LEAN_NUM_THREADS=3 bash scripts/verify-comparator.sh
```

The script compares both theorem statements, checks the allowed axioms,
and replays the proof using Lean and the bundled NanoDa and con-ron
checkers. It supplies the extra kernel commands through a temporary
local configuration. The submitted JSON carries Palomar's intake fields.

For a Palomar submission from the parent repository, use `ZF180` as the
project path and `ZF180/comparator.json` as the configuration path at the
submitted commit. For a standalone submission, use the default root paths
and include the repository MIT licence at the standalone repository root.
[Palomar submission requirements](https://palomar-registry.org/how-to-submit)

## Build the paper

Build the [paper](../paper/zf180.tex) with Tectonic from the project root.

```sh
(cd paper && tectonic zf180.tex)
```

With TeX Live, run `pdflatex zf180.tex` twice from `paper/`. For arXiv,
put `zf180.tex` and `transition-table.tex` at the root of the source
archive. The bibliography is included in the main TeX file.
[arXiv TeX submission guide](https://info.arxiv.org/help/submit_tex.html)

## Local verification record

On December 2, 2026, the package built from a standalone copy on Linux
arm64 with Lean 4.35.0 and cached Mathlib dependencies. The build and
17-declaration audit took 17 minutes 8 seconds and peaked at 1.23 GiB
process RSS under the 1,536 MiB Lean cap. Sandboxed Comparator took
7 minutes 6 seconds and matched both statements. Lean, NanoDa, and
con-ron accepted the proof export.

The paper built with pdfLaTeX from TeX Live 2025 and with Tectonic.
All 360 transitions in both rendered appendices matched the literal table.
