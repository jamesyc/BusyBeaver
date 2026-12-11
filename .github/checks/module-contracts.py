"""Audit all component signatures/axioms and optionally compare an explicit baseline.

The report describes every exported Turing declaration, not a selected facade.
Type hashes use SHA-256 of a canonical table of Lean expression nodes. They are
change detectors, not proof certificates; the Lean kernel checks the source.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

from library_graph import modules

ROOT = Path(__file__).resolve().parents[2]
FORMAT = 2


def audit(names, batch_size):
    result = {}
    for start in range(0, len(names), batch_size):
        batch = names[start:start + batch_size]
        checked = subprocess.run(
            ["lean", "-M4096", "--run", ".github/checks/ModuleContracts.lean", *batch],
            cwd=ROOT, text=True, stdout=subprocess.PIPE, check=True)
        received = set()
        for line in checked.stdout.splitlines():
            record = json.loads(line)
            name = record["module"]
            if name not in batch or name in received:
                raise RuntimeError(f"Unexpected or duplicate module report: {name}")
            received.add(name)
            declarations = {}
            for decl in record["declarations"]:
                declaration = decl.pop("name")
                node_table = json.dumps(decl.pop("type"), ensure_ascii=False, separators=(",", ":"))
                decl["type_sha256"] = hashlib.sha256(node_table.encode()).hexdigest()
                # These dependencies are sets; traversal order is not an interface change.
                decl["axioms"] = sorted(decl["axioms"])
                decl["private_type_dependencies"] = sorted(decl["private_type_dependencies"])
                declarations[declaration] = decl
            result[name] = {"declarations": dict(sorted(declarations.items())),
                            "aliases": sorted(record["aliases"], key=lambda row: row["name"])}
        if received != set(batch):
            raise RuntimeError(f"Missing module reports: {sorted(set(batch) - received)}")
        print(f"Audited {start + len(batch)}/{len(names)} components.", flush=True)
    return {"format": FORMAT, "lean_toolchain": (ROOT / "lean-toolchain").read_text().strip(),
            "modules": dict(sorted(result.items()))}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*")
    parser.add_argument("--batch-size", type=int, default=24)
    parser.add_argument("--output", type=Path, default=Path(".lake/reports/public-contracts.json"))
    parser.add_argument("--baseline", type=Path, help="compare with a previously reviewed complete report")
    args = parser.parse_args()
    if args.batch_size <= 0:
        parser.error("--batch-size must be positive")
    available = modules(ROOT)
    names = sorted(args.modules or available)
    missing = set(names) - available.keys()
    if missing:
        parser.error(f"Unknown components: {sorted(missing)}")
    report = audit(names, args.batch_size)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    if args.baseline:
        previous = json.loads(args.baseline.read_text())
        if previous["format"] != FORMAT:
            raise SystemExit("Module contract formats differ; regenerate the baseline with this checker.")
        changed = sorted(name for name in set(previous["modules"]) | set(report["modules"])
                         if previous["modules"].get(name) != report["modules"].get(name))
        if changed or previous["lean_toolchain"] != report["lean_toolchain"]:
            raise SystemExit("Module contracts changed; review the new report: " + ", ".join(changed))
    print(f"All {len(names)} component signatures and public axiom dependencies checked.")
