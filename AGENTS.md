# Maintaining the proof packages

Start with the machine’s README, paper, theorem statements, and reproduction instructions.
For PA196, read the [paper](PA196/paper/pa196.tex), [statements](PA196/docs/result.md), and
[reproduction instructions](PA196/docs/reproduction.md).

## Package layout

- Keep one top-level folder per machine. The root README indexes the machines and links to reproduction
  instructions. Keep the repository license, ignore rules, and check dispatcher at the root.
- For new or migrated machines, use `data/` for the literal table and reference data, `paper/` for TeX and
  PDF, `docs/` for reproduction and provenance, and `scripts/` for checks, generators, and replay tools.
  Each machine’s `scripts/check.sh` runs source checks in Python-only CI. Its `--full` mode builds and
  audits the proof.
- Use `formalization/` as the machine’s Lake project, with the toolchain, Lake files, manifest, and
  machine-specific Lean modules there. Pin Lean 4.36.0 and a compatible mathlib revision. For a port, first
  build and audit the existing layout on the target toolchain.
- Migrate only the selected machines. Prioritize the smallest ZF, I3, and I0 machines, plus ZF192. Preserve
  other machines’ required support libraries and declaration namespaces.

## Shared library and dependencies

- The repository root is the `Turing` Lake package. Migrated machines require `../..` from `formalization/`
  and import `Turing.*`. Consult the [Turing library guide](Turing/README.md) before writing a proof and
  update it when public imports, obligations, or workflows change.
- Prefer existing mathlib, Foundation, and Turing results. Organize project-owned proofs by mathematical
  object or operation under `Turing.*`. One machine is enough to justify an extraction when a related
  machine could reuse the proof with different data or semantics.
- Keep machine and Palomar names out of the library, including imports and comments. Machines own their
  literal inputs, decoder certificates and leaf bounds, startup replays, compatibility with historical
  statements, and final theorem assembly.
- Import Foundation under its own name and publish local declarations under Turing. Check public
  declarations and aliases with `lake env lean --run .github/checks/NamespaceOwnership.lean`. Compile
  public consumer examples with their actual imports. Test distinct import boundaries in separate Lean
  processes.
- Keep modified dependencies, licenses, original validation records, and pinned provenance in `Vendor/`.
  Mirror the complete upstream Cryptids module folder in `Vendor/Cryptids/Cryptids/`. Keep compatibility
  patches in `Vendor/CryptidsPort/` and optional translations in its `Bridge/` package. Core Turing must
  build without Cryptids.
- When a vendor pin changes, update source hashes, subtree and license IDs, and patch notes. Compare the
  prepared port from the mirror and upstream checkout. Where adapted code originated in this repo, check
  both versions’ semantics and retain contributor notices.

## Portability and verification

- Keep one maintained source copy. Pin externally fetched dependencies to immutable revisions. For
  unpublished work, document the standalone export via the machine’s `scripts/export.sh` and the common
  `Turing/export.sh`. Include root Lake files, library sources, dependencies selected by the manifest, and
  their notices. Build it in a fresh directory with the original checkout and removed providers off the
  import path.
- Keep `Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, and `formalization.yaml` at
  the Lake project root. Preserve exact machine bytes, published declarations and types, and explicit
  assumptions. The Challenge uses Palomar-supported statement imports. The Solution proves the claims
  independently of Challenge placeholders. Audit every compared declaration against explicit permitted
  axioms.
- Add new machine folder names to the dropdown in `.github/workflows/palomar-preflight.yml`.
  Preflight finds the project at `<machine>/formalization` or the machine root in the selected commit.
  Keep paper, metadata, and README links synchronized.
- Publication CI discovers machines via their check scripts and Lake manifests. Keep new package paths and
  build inputs covered by `.github/ci.py`. The `publication` job aggregates the selected checks.
- Run `bash check.sh` for packaging changes. For proof, dependency, or import changes, build affected
  targets and consumers, audit axioms, and independently replay substantial changes. Record the actual
  toolchain, checked statements, and completed replay results for the verified source.
- Batch edits before long builds. Delegate long builds, axiom audits, and Comparator replays to a GPT-6.2
  Sol subagent to monitor through exit and investigate failures. When only verification remains, report its
  status and ask the user for the next task while the agent continues.

## Existing machine contracts

- **I3-276.** Build Challenge, Solution, and HaltGate. Keep `I3_276.exactClaim` and
  `I3_276.nonhalting_iff_consistency` in Comparator and the axiom audit. Check the literal table,
  106,890-step startup, and reference decoder graph.
- **ZF171.** Preserve all four compared theorems and intermediate audit declarations. Compare with
  `ZF171/docs/axioms.txt` and the independent Python decoder. Have the Lean printer enumerate the native
  program’s own labels and check its exit status before hashing its output.
- **PA196.** Keep the literal proof in the default build and both compared declarations in the audit.
  Preserve the separate Lake project and the namespaces of `ProofSources/PA196/Engine` and
  `ProofSources/PA196/ArithmeticSupport`.
- **ZF209 and ZF207.** Preserve their standalone Challenges, exact tables, explicit assumptions, per-process
  memory caps, final axiom audits, and independent replays. For ZF207, regenerate `paper/machine-table.tex`
  with `scripts/machine_table.py` and keep `scripts/compare_zf209.py` passing.
- **I3-380.** Preserve its standalone Challenge, literal table, decoder reference, and consistency and
  arithmetic soundness assumptions. Keep the paper appendix synchronized with `data/zfc-i3-native-380.tm`.
  Run `bash scripts/check.sh --full` from the machine folder and compare `PalomarI3380.exactClaim`.
- **ZF192.** Preserve the standalone project, exact table, blank-run replay, checked register invariants,
  and both compared statements. Audit the calibration and simulation declarations as well.

Use the designated inputs, keep papers self-contained, and verify attribution. Keep publication artifacts
scoped to the authorized machines and exclude caches, experiments, and private material. Leave changes
uncommitted. Commit, push, release, or change visibility only on the user’s instruction.
