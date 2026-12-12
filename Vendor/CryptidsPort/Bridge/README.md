# Cryptids interoperability

Import `TuringCryptids.RegisterMachine` to translate a Cryptids register
program and state and apply `run_map`, `halts_iff`, or `halts_bypass_iff`.
The translation takes arbitrary finite register and label counts. Resolve a
structured register program with the native Turing tree API before translating
it to upstream register instructions.

Require the `TuringCryptids` Lake package at `Vendor/CryptidsPort/Bridge`. Its default
provider is the repository's pinned Lean 4.36 Cryptids port. To use a
compatible provider of your own, list it as a direct requirement in the
consumer project and run `lake update` there. Lake resolves the transitive
Cryptids dependency to the same package. For example, adjust the two paths
in this consumer lakefile.

```toml
[[require]]
name = "TuringCryptids"
path = "../BusyBeaver/Vendor/CryptidsPort/Bridge"

[[require]]
name = "Cryptids"
path = "../my-lean436-cryptids"
```

For example, a consumer can apply the equivalence to any register program.

```lean
import TuringCryptids.RegisterMachine

open ZfcIndependentTm.VMCorrectness TuringCryptids.RegisterMachine

example {r p : Nat} (prog : RMProg r p) (s : RMState r p) :
    RMHalts prog s ↔ Turing.PartialRun.Halts (Turing.RegisterMachine.step (program prog)) (state s) :=
  halts_iff prog s
```

`TuringCryptids.UnaryHardware` checks the transition rows of a Cryptids
binary machine against the native left-shift unary hardware specification.
`TuringCryptids.CGB2` proves that Turing and Cryptids derive the same
refutation code in their respective operand orderings. It identifies the native proof codes with `Cryptids.Zf173.CGB2Calc`
and uses the operand translation in `Cryptids.Zf173.CGB2Iso`.

The register bridge uses the upstream `Cryptids.Zf173.Core.RMDefs` module.
The repository's port applies its Lean 4.36 compatibility changes to the
pinned original sources. [Provider and notices](../..)
