# Reproducing ZF186

Run the commands below from the `ZF186` directory.

## Check the machine and certificates

Use Python 3.10 or newer.

```sh
bash scripts/check.sh
```

The script verifies the exact bytes of `data/zf186.tm` and checks the rows against
the Challenge, the Solution, and the included paper appendix. It replays the
blank-tape startup, recovers the decoder and register program from the table,
and compares the recovered data with [data/source.json](../data/source.json)
and the Lean certificates.

## Build the proof and audit its axioms

Use elan to pick up Lean 4.35.0 from `lean-toolchain`.
[Install elan](https://github.com/leanprover/elan)

Fetch the Mathlib cache to save build time, then run the full check.

```sh
lake exe cache get
LEAN_NUM_THREADS=3 bash scripts/check.sh --full
```

The cache is optional. The full check repeats the source checks, builds the
Palomar Challenge and Solution, and audits 13 declarations, including both
compared theorems and the startup, simulation, and calibration results. The
audit permits `propext`, `Classical.choice`, and `Quot.sound`. The build and
audit use one worker and a 1,536 MiB memory cap per Lean process.

## Replay with Comparator

Use Linux with Bubblewrap installed and user namespaces enabled.
Comparator matches both Solution statements against the Challenge and
checks the proof export with Lean and NanoDa.

```sh
lake comparator --config comparator.json
```

For a Palomar submission, use `ZF186` as the project directory and
`ZF186/comparator.json` as the configuration path at the submitted commit.
[Palomar submission requirements](https://palomar-registry.org/how-to-submit)

## Build the paper

Build the standalone LaTeX source with Tectonic.

```sh
tectonic --outdir paper paper/zf186.tex
```

## Local verification

On November 30, 2026, the source checks, full build, and 13-declaration axiom
audit passed with Lean 4.35.0 on Linux arm64. The cached build and audit took
36 seconds and peaked at 1.21 GiB process RSS. In that verification run,
sandboxed Comparator matched both statements, and Lean and NanoDa accepted
the proof export.
