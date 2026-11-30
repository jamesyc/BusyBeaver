# Reproducing I0-469

Run the following commands from `I0-469` in a checkout of the repository.
Use Python 3.10 or later and elan on `PATH`. The package pins Lean 4.35.0
and Mathlib. Lake resolves the shared libraries from the checkout.

```sh
export LEAN_NUM_THREADS=1
bash scripts/check.sh
lake exe cache get  # Optional binary cache for the pinned mathlib dependencies
bash scripts/check.sh --full
```

The source check verifies the exact machine bytes, named-to-numbered row
correspondence, reference-table patches, the canonical decoder input and
generated Lean inputs. The full check builds the Solution, standalone
Challenge, and the named proof and interpretation targets. It runs the axiom
audit after a successful build. The replay verifies successive intervals of
at most 2,000 steps with a shared composition theorem. The project caps each
Lean compiler at 2,560 MiB. Use the 4 GiB setting for local verification.

For the independent comparison, run on Linux with Bubblewrap and user
namespaces enabled.

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config comparator.json
```

## Palomar

Select project `I0-469` and configuration `I0-469/comparator.json`.
Comparator checks the standalone independence theorem
`PalomarI0469.Standalone.exactClaim`, the loader replay, and the state-merge
equivalence. It also checks the supplied `i0Axiom` and `haltingArithmetic`
definitions. The former is the proper-ultrapower membership-language
sentence. The latter is the Σ₁ trace assertion for this literal machine.

The Challenge imports only Lean's `Std`. The package uses the
repository-root [MIT licence](../../LICENSE) and the project-local
[formalization metadata](../formalization.yaml). Palomar records a public
commit's full SHA. [Submission requirements](https://palomar-registry.org/how-to-submit)

## Local verification

A clean Linux ARM64 build on November 30, 2026 used Lean 4.35.0 and the
pinned Mathlib dependency cache. It compiled all 694 package modules and
391 shared support modules.
Each build batch ran under a 4 GiB limit with swap disabled. One batch peaked
at 2.96 GiB. Nine concrete formula-checking modules needed the checked-in
2,560 MiB compiler limit. The audit checked 505 declarations. The full
independence theorem depends only on `propext`, `Classical.choice` and
`Quot.sound`.

Sandboxed Comparator matched the three theorems and both definitions.
The bundled NanoDa kernel accepted the full Solution export in about
34 minutes. Memory for the entire run through that verdict peaked at
3.77 GiB. A separate replay with Lean’s default kernel reached 3.29 GiB
of memory.

The packaged Challenge and Solution produced these SHA-256 digests on
both Linux ARM64 and macOS.

| Export | SHA-256 |
| --- | --- |
| Challenge | `836b18a411feae2c771a09d9bde3c30699ae233f47332ea90641fd130dff5e55` |
| Solution | `360f9fef65b0e636da6ad09adc2a15c829db28b26b72da522eebf4d7140a79e6` |

The registry-pinned advisory con-ron checker ran locally under Linux x86-64
emulation. It reached its 30-minute time limit at 3.91 GiB and returned
no verdict. [Palomar verification profile](https://github.com/PalomarRegistry/PalomarSubmission/blob/351a8fde2398f75215fc3e4ada37061d0ef4f151/verification-profile.json)
