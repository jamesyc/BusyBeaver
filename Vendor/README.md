# Vendored Lean libraries

`Foundation/` contains the Lean 4.36 port used by ZF171 and I3-276. The
upstream base is FormalizedFormalLogic/Foundation at
`b2d8f55e995dede4fdb809423bb4e83f55c14446`. The migrated files carry
the local proof-performance and mathlib compatibility changes. The previous
ZF171 directory records the exact source bytes used to consolidate this copy.
[Upstream revision](https://github.com/FormalizedFormalLogic/Foundation/tree/b2d8f55e995dede4fdb809423bb4e83f55c14446)
· [Pre-migration ZF171 source](https://github.com/jamesyc/BusyBeaver/tree/8510b42fd1a7d78468ad7649a0e23424492e4719/ZF171/Vendor/Foundation)
· [Apache-2.0 license](FOUNDATION_LICENSE)

The two Foundation JSON records came from the I3-276 package. They identify
upstream sources and their tree at the recorded revision. Use the checked-in
Lean files to reproduce the patched build.
[Provenance](FOUNDATION_UPSTREAM_PROVENANCE.json) · [Upstream tree](FOUNDATION_UPSTREAM_TREE.json)

[`Cryptids/Cryptids/`](Cryptids/Cryptids) mirrors the entire upstream `Cryptids/`
source directory at Google DeepMind commit `272ee417001e81d245a497d6b3ceb1e8ecd0a380`
(Lean 4.35.0-rc4). CI checks the directory's Git tree ID
`f4b8ba8c08184526f0b365a17441f68309682558` and the upstream license.
[Upstream directory](https://github.com/google-deepmind/cryptids/tree/272ee417001e81d245a497d6b3ceb1e8ecd0a380/Cryptids) · [Apache-2.0 license](Cryptids/LICENSE)

For Lean 4.36, require the `Cryptids` package at [`CryptidsPort/`](CryptidsPort).
Its manifest selects the `Cryptids.*` modules supported by the port. Preparation
verifies their upstream SHA-256 hashes and applies the compatibility, performance,
and arithmetic calibration patch in `CryptidsPort/.lake/config/prepared`.
The port includes the upstream generic machine definitions and the standard-
and nonstandard-model PA halting proofs. It omits the concrete machine loaders
whose tables live outside the mirrored source directory.
Set `CRYPTIDS_UPSTREAM` to a Git checkout containing the pin to prepare from
that revision instead. Additional upstream modules can have dependencies outside
the mirrored directory and need individual porting before use.
[Selected sources](CryptidsPort/sources.json) · [Patch](CryptidsPort/lean436.patch)

The [register bridge](CryptidsPort/Bridge) relates upstream register programs
to native Turing register semantics. It is a separate Lake package named
`TuringCryptids`. The core Turing library builds independently of Cryptids.
