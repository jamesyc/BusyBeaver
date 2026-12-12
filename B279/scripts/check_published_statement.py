#!/usr/bin/env python3
"""Check the original B279 statement excerpts and their machine-local projection."""

import argparse
import hashlib
import importlib.util
from pathlib import Path
import re

MACHINE = Path(__file__).resolve().parents[1]
ROOT = MACHINE.parent
PROJECT = MACHINE / "formalization"
GENERATED = PROJECT / "Berkeley_279" / "PublishedStatement.lean"
BASELINE_COMMIT = "c82b9c4b5168ec994175ca488db01ffc7e011950"
BASELINE_SHA256 = "c52f8ad341304c6c19b952f0c7d098f2f6a48edb6f88919cb8327dc196c7a946"

HISTORICAL = {
    "Turing/Logic/Membership": "Theory Derives Consistent",
    "Turing/Logic/Membership/TheorySemantics": "Theory.Models",
    "Turing/Logic/Membership/Extensions": "extend",
    "Turing/Theory/ZF/Axioms": "fixedExt fixedEmpty fixedPair fixedUnion fixedPower fixedOmega fixedFoundation separationFormula functionalityFormula replacementFormula sepIndex repAIndex repBIndex repCIndex separationSchema replacementSchema FixedAxiom Axiom",
    "Turing/Logic/Membership/ArithmeticSoundness": "ArithmeticReading Represents Sound",
    "Turing/Logic/Membership/SigmaReading": "sigmaReading",
    "Turing/Theory/Berkeley/Sentence": "bijection initialOrdinal criticalPoint berkeleyAt berkeleyAxiom",
    "Turing/Theory/Berkeley/Extension": "withBerkeley",
    "Turing/Theory/Berkeley/ZF": "zfBerkeley",
    "Turing/Machine/Packed": "run",
    "Turing/Machine/Packed/Simulation": "HaltsFrom",
    "Berkeley_279/Machine/Literal": "machine",
    "Berkeley_279/Theory/Axiom": "Axiom Provable Consistent Model",
    "Berkeley_279/Theory/Soundness": "RepresentsArithmetic ArithmeticSigma1Sound",
    "Berkeley_279/Statement": "haltingSentence MachineConsistencyGoal IndependenceChallenge",
}

SHARED = {
    "Turing/Logic/Membership": "Formula lift rename shift substMap subst Bound pushValue eval Context ContextSub Row shiftContext ND sourceIff allPrefix Closed Neg",
    "Turing/Logic/Membership/Equality": "fixedRefl fixedSym fixedTrans fixedEqElem",
    "Turing/Logic/Membership/UncheckedSetFormula": "UncheckedSetFormula falsity eq mem both either implies neg iff every someSet eachIn someIn allOf anyOf empty subset successor numeral unorderedPair orderedPair graphValue functionOn functionInto inductiveSet omegaSet transitive ordinal hierarchy rank",
    "Turing/SetTheory/Classes/CodedSatisfaction": "syntaxRow validRow syntaxCode agreesAway atomicTruth rowTruth truthSet mappedAssignment internallyElementaryOn",
    "Turing/SetTheory/Arithmetic/Internal": "Empty Succ Pair OrderedPair At FunctionOn Inductive Omega NatObject Numeral Add Mul BitCons",
    "Turing/Logic/History": "Configuration",
    "Turing/Arithmetic/SigmaSyntax": "ArithTerm SigmaFormula ArithTerm.bound SigmaFormula.bound ArithTerm.value SigmaFormula.value ArithTerm.natValue SigmaFormula.natEval",
    "Turing/SetTheory/Arithmetic/SigmaEvaluation": "ArithTerm.graph SigmaFormula.internalEval",
    "Turing/Machine/Packed/Format": "Row RowFormat Table standard width capacity radix Table.lookup decode",
    "Turing/Machine/Packed": "Configuration blank Machine StandardMachine Machine.ofLiteral Machine.rowCode Machine.row? step",
    "Turing/Machine/Binary": "Action Transition",
    "Turing/Machine/Binary/StateEncoding": "StateEncoding",
    "Turing/Machine/Packed/SymbolicTable": "rowTargetCodes stateCodes StateLabel start_mem_stateCodes row_target_mem_stateCodes stateEncoding startLabel symbolicTable",
    "Turing/Logic/SetGraphs": "natObject",
    "Turing/Logic/Arithmetic": "addition multiplication bitCons",
    "Turing/Logic/TapeFormulas": "Levels someConfig leftMove move",
    "Turing/Logic/BinaryHistoryFormula": "successfulRow binaryStep atConfiguration binaryHistory",
    "Turing/Logic/BinaryHaltingFormula": "blankStart missingRows missingRow missingRowFormula binaryHalting",
    "Turing/Logic/PackedHaltingFormula": "packedHalting packedBlankHalting",
    "Berkeley_279/Machine/Literal": "packedLiteral",
}

# Fingerprints of the localized statement and the ordered, unmodified shared excerpts.
PUBLISHED_SHA256 = "d2b49babaa91534872dacb30d5f8cfd06b2f98f52494af52475f8a7d9c333a4c"
SHARED_SHA256 = "68ffafef817e93e2d07280b680cd8e3ba054df2497429c1345366810aa359ecc"

spec = importlib.util.spec_from_file_location(
    "b279_current_projection", MACHINE / "scripts" / "generate_challenge.py"
)
projection = importlib.util.module_from_spec(spec)
spec.loader.exec_module(projection)

HEADER = """module
public import Berkeley_279.Statement

/-!
# Original published B279 statement definitions

Generated from the original published Challenge by
`scripts/check_published_statement.py --write --baseline PATH`. These definitions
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
        ("namespace Turing.Machine.Packed", "namespace Packed\nopen Turing.Machine.Packed"),
        ("end Turing.Machine.Packed", "end Packed"),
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
    if module == "Berkeley_279/Statement":
        # The original execution semantics now lives only in the historical
        # machine projection; no compatibility runner remains in Turing.
        text = text.replace("open Turing.Machine.Packed", "open Turing.Machine.Packed Packed")
    if module == "Berkeley_279/Machine/Literal":
        # The unchanged literal has one maintained source copy.
        text = re.sub(r"\bpackedLiteral\b", "Berkeley_279.Machine.packedLiteral", text)
    if module == "Turing/Logic/Membership/SigmaReading":
        # Spell the original Nat specialization using the canonical evaluator.
        text = text.replace("standard := SigmaFormula.natEval",
                            "standard := SigmaFormula.value (V := Nat)")
    if module == "Berkeley_279/Theory/Soundness":
        text = re.sub(r"\bsigmaReading\b", "FirstOrder.sigmaReading", text)
    return text


def normalize_shared(module: str, text: str) -> str:
    # These declarations are used at universe zero in the original statement.
    # The refactor added a universe parameter without changing their fields/bodies.
    if module == "Turing/Machine/Binary":
        assert text.count("(Q : Type u)") == 2
        text = text.replace("(Q : Type u)", "(Q : Type)")
    elif module == "Turing/Logic/Membership/Equality":
        # A later semantic theorem added this binder after all four selected
        # closed formulas. It is not an argument of any selected declaration.
        tail = "variable {V : Type u} (mem : V → V → Prop)\nend Turing.Logic.Membership\nend\n"
        assert text.endswith(tail)
        text = text[:-len(tail)] + "end Turing.Logic.Membership\nend\n"
    return text


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    parser.add_argument("--baseline", type=Path,
                        help=f"Original B279 Challenge.lean from commit {BASELINE_COMMIT}")
    args = parser.parse_args()
    if args.write and not args.baseline:
        parser.error("--write requires --baseline")

    hashes = []
    for module, names in SHARED.items():
        source = ROOT if module.startswith("Turing/") else PROJECT
        current = projection.project_section(source, module, names)
        hashes.append(sha256(normalize_shared(module, current)))
    assert sha256("".join(hashes)) == SHARED_SHA256, "Shared historical declarations changed"

    if args.baseline:
        original = args.baseline.read_text()
        assert sha256(original) == BASELINE_SHA256, "Not the pinned original Challenge"
        originals = sections(original)
        for (module, names), digest in zip(SHARED.items(), hashes, strict=True):
            assert sha256(select(originals[module], module, names)) == digest, module
        historical = [localize(module, select(originals[module], module, names))
                      for module, names in HISTORICAL.items()]
        expected = HEADER + "\n".join(historical) + FOOTER
        assert sha256(expected) == PUBLISHED_SHA256, "Historical projection has changed"
        if args.write:
            GENERATED.write_text(expected)
    assert sha256(GENERATED.read_text()) == PUBLISHED_SHA256, "PublishedStatement.lean has changed"
    print(f"Historical statement and {len(SHARED)} shared declaration groups checked.")


if __name__ == "__main__":
    main()
