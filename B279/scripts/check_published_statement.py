#!/usr/bin/env python3
"""Check the original B279 statement excerpts and their machine-local projection."""

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re

MACHINE = Path(__file__).resolve().parents[1]
ROOT = MACHINE.parent
PROJECT = MACHINE / "formalization"
SNAPSHOT = MACHINE / "data" / "published-statement.json"
GENERATED = PROJECT / "Berkeley_279" / "PublishedStatement.lean"
BASELINE_COMMIT = "c82b9c4b5168ec994175ca488db01ffc7e011950"
BASELINE_SHA256 = "c52f8ad341304c6c19b952f0c7d098f2f6a48edb6f88919cb8327dc196c7a946"
SNAPSHOT_SHA256 = "5e5b9377e4d5fe0a9f8f68d1c86a76d721cad99259a04cfed99db6b058b98342"

spec = importlib.util.spec_from_file_location(
    "b279_current_projection", MACHINE / "scripts" / "generate_challenge.py"
)
projection = importlib.util.module_from_spec(spec)
spec.loader.exec_module(projection)

HEADER = """module
public import Berkeley_279.Statement

/-!
# Original published B279 statement definitions

Generated from the pinned excerpts in `data/published-statement.json` by
`scripts/check_published_statement.py --write`. These machine-local definitions
retain the original hypothesis predicates. Shared syntax and the literal table
are checked against the original source projection by the same script.
The corresponding equality and transport proofs are in
`Berkeley_279.PublishedStatementEquivalence`.
-/

@[expose] public section
namespace Berkeley_279.Published

open Turing.Logic.Membership Turing.Logic.FirstOrder

"""
FOOTER = "\nend Berkeley_279.Published\n"


def sha256(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


def sections(text: str) -> dict[str, str]:
    """Read the module-marked sections of the original standalone Challenge."""
    markers = list(re.finditer(r"(?m)^-- (.+)\.lean\nsection\n", text))
    tail = text.index(
        "\nnamespace Berkeley_279\n\nopen Turing.Machine.Packed\n\n"
        "theorem nonhalting_iff_consistency"
    )
    return {
        marker[1]: text[marker.start(): markers[i + 1].start()
                       if i + 1 < len(markers) else tail].rstrip() + "\n"
        for i, marker in enumerate(markers)
    }


def select(section: str, module: str, names: str) -> str:
    """Retain exact declaration text and its original namespace commands."""
    prefix = f"-- {module}.lean\nsection\n"
    assert section.startswith(prefix) and section.endswith("\nend\n")
    text = section[len(prefix):-len("end\n")]
    positions = [match.start() for match in projection.COMMAND.finditer(text)] + [len(text)]
    selected = []
    remaining = set(names.split())
    for start, end in zip(positions, positions[1:]):
        block = text[start:end].rstrip()
        declaration = projection.DECLARATION.match(block)
        if declaration is not None and declaration[1] in remaining:
            selected.append(block)
            remaining.remove(declaration[1])
        elif projection.SCOPING.match(block):
            selected.append(block)
    assert not remaining, f"{module}: missing historical declarations {sorted(remaining)}"
    return prefix + "\n".join(selected) + "\nend\n"


def localize(module: str, text: str) -> str:
    """Rename historical namespaces only; do not alter a predicate body."""
    substitutions = [
        ("Turing.Logic.Membership.ArithmeticReading", "Membership.ArithmeticReading"),
        ("Turing.Logic.Membership.Theory", "Membership.Theory"),
        ("namespace Turing.Logic.Membership", "namespace Membership"),
        ("end Turing.Logic.Membership", "end Membership"),
        ("namespace Turing.Logic.FirstOrder", "namespace FirstOrder"),
        ("end Turing.Logic.FirstOrder", "end FirstOrder"),
        ("Turing.Theory.ZF", "ZF"),
        ("Turing.Theory.Berkeley", "Berkeley"),
        ("namespace Berkeley_279.Machine", "namespace Machine"),
        ("end Berkeley_279.Machine", "end Machine"),
        ("namespace Berkeley_279.Theory", "namespace Theory"),
        ("end Berkeley_279.Theory", "end Theory"),
        ("namespace Berkeley_279\n", "namespace Statement\n"),
        ("end Berkeley_279\n", "end Statement\n"),
    ]
    for old, new in substitutions:
        text = text.replace(old, new)
    if module == "Berkeley_279/Machine/Literal":
        # The unchanged literal has one maintained source copy.
        text = re.sub(r"\bpackedLiteral\b", "Berkeley_279.Machine.packedLiteral", text)
    if module == "Berkeley_279/Theory/Soundness":
        text = re.sub(r"\bsigmaReading\b", "FirstOrder.sigmaReading", text)
    return text


def normalize_shared(module: str, text: str) -> str:
    # These declarations are used at universe zero in the original statement.
    # The refactor added a universe parameter without changing their fields/bodies.
    if module == "Turing/Machine/Binary":
        assert text.count("(Q : Type u)") == 2
        text = text.replace("(Q : Type u)", "(Q : Type)")
    elif module == "Turing/Machine/Packed/Simulation":
        assert text.count("{State : Type u}") == 1
        text = text.replace("{State : Type u}", "{State : Type}")
    return text


def check_baseline(snapshot: dict, original: str) -> None:
    assert sha256(original) == BASELINE_SHA256, "Not the pinned original Challenge"
    originals = sections(original)
    for entry in snapshot["historical"]:
        assert select(originals[entry["module"]], entry["module"], entry["names"]) == entry["source"]
    for entry in snapshot["shared"]:
        assert sha256(select(originals[entry["module"]], entry["module"], entry["names"])) == entry["sha256"]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    parser.add_argument("--baseline", type=Path, help="Also verify excerpts against these exact original Challenge bytes")
    args = parser.parse_args()

    raw = SNAPSHOT.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == SNAPSHOT_SHA256, "Historical statement snapshot changed"
    snapshot = json.loads(raw)
    assert snapshot["commit"] == BASELINE_COMMIT and snapshot["challenge_sha256"] == BASELINE_SHA256
    if args.baseline:
        check_baseline(snapshot, args.baseline.read_text())
    for entry in snapshot["historical"]:
        assert sha256(entry["source"]) == entry["sha256"]
    for entry in snapshot["shared"]:
        module = entry["module"]
        source = ROOT if module.startswith("Turing/") else PROJECT
        current = projection.project_section(source, module, entry["names"])
        assert sha256(normalize_shared(module, current)) == entry["sha256"], f"Shared historical statement declarations changed: {module}"

    expected = HEADER + "\n".join(localize(entry["module"], entry["source"])
                                   for entry in snapshot["historical"]) + FOOTER
    if args.write:
        GENERATED.write_text(expected)
    else:
        assert GENERATED.read_text() == expected, "PublishedStatement.lean differs from the pinned historical projection"
    print(f"Historical statement: {len(snapshot['historical'])} excerpt groups and {len(snapshot['shared'])} shared declaration groups checked.")


if __name__ == "__main__":
    main()
