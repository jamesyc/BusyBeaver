#!/usr/bin/env python3
"""Generate the Challenge from the frozen published statement definitions."""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def declarations(path: str, start: str, end: str | None = None) -> str:
    source = (ROOT / path).read_text()
    begin = source.index(start)
    return source[begin:source.index(end, begin) if end else None].strip() + "\n"


def published_theory() -> str:
    # Keep standalone statement names and declaration bodies independent of shared proof code.
    path = ROOT / "formalization/ZF171/StatementTheory.lean"
    frozen = path.read_bytes()
    expected = "a6f9fcda4c8525b1674e59f7e02aff425e7822eca7e9704a0b19aa93342212e8"
    if hashlib.sha256(frozen).hexdigest() != expected:
        raise SystemExit(f"{path} differs from the standalone statement theory")
    source = frozen.decode("utf-8")
    return source[source.index("namespace ZF171.Statement.Arithmetic") :].strip() + "\n"


def published_history() -> str:
    return declarations("formalization/ZF171/StatementHistory.lean", "namespace ZF171.Logic")


def statement() -> str:
    chunks = [
        """module

public import Mathlib.Computability.TuringMachine.Tape
public import Mathlib.SetTheory.ZFC.Basic

/-!
# ZF171 on the blank tape

The table is the supplied 171-state candidate with SHA-256
49f8c8288ff7166d3875938a09473964e78432e7723976d6cefc6ee37b970dd5.
Read each row at symbol zero, then one. State zero starts on the blank tape.
An undefined transition ends a computation.

The compared statements concern the literal machine, its O'Rear calibration,
and both unprovability directions in ordinary first-order ZF.
-/

@[expose] public section
""",
        declarations("formalization/ZF171/StatementBinary.lean", "namespace ZF171", "theorem execute_succ"),
        "end ZF171\n",
        declarations("formalization/ZF171/Table.lean", "namespace ZF171"),
        declarations("formalization/ZF171/Machine.lean", "namespace ZF171", "set_option maxRecDepth"),
        "end ZF171\n",
        published_theory(),
        published_history(),
        declarations("formalization/ZF171/StatementORear.lean", "namespace ConjectureMachines",
                     "namespace ZF171"),
        """namespace ZF171
open ZF171.Statement.Theory

/-- Exact standard-run calibration to the enumerated Hilbert presentation. -/
theorem halts_iff_refutation : Halts ↔ ConjectureMachines.ZFInconsistent := by
  sorry

/-- Actual nonhalting in the Lean metatheory. -/
theorem nonhalting : ¬ Halts := by
  sorry

/-- A closed first-order sentence describes literal halting in every small ZF model.
Ordinary first-order ZF has no derivation of that sentence. -/
theorem unprovable_halting_sentence :
    ∃ H : Formula, ZF171.Logic.RepresentsHalting H ∧ ¬ Provable H := by
  sorry

/-- One fixed closed sentence describes literal blank-tape halting inside every
ZF model. Consistency rules out a proof of its negation, and arithmetic
Σ₁-soundness gives both unprovability statements for the same sentence. -/
theorem two_sided_independence :
    ∃ H : Formula, ZF171.Logic.RepresentsHalting H ∧
      (Consistent → ¬ Provable (Neg H)) ∧
      (ArithmeticSigma1Sound → ¬ Provable H ∧ ¬ Provable (Neg H)) := by
  sorry

end ZF171
""",
    ]
    result = "\n".join(chunks)
    if hashlib.sha256(result.encode()).hexdigest() != "4092e811594f7cce2fdef3a0a2c671c720a39aaa585541c591259e7a6ecd0203":
        raise SystemExit("Generated Challenge differs from the published statement")
    return result

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    outputs = {
        "formalization/Challenge.lean": statement(),
    }
    for name, result in outputs.items():
        dest = ROOT / name
        content = result.encode("utf-8")
        if args.check:
            if dest.read_bytes() != content:
                raise SystemExit(f"{name} differs from the defined statement blocks")
        else:
            dest.write_bytes(content)
