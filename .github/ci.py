"""Select publication checks and cache their Lake build products."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / "checks"))
from library_graph import imports as source_imports

ROOT = Path(__file__).resolve().parents[1]
VENDOR = Path("Vendor")
PORT = VENDOR / "CryptidsPort"
BRIDGE = PORT / "Bridge"
CHECKS = Path(".github/checks")
LAKE_FILES = ("lakefile.toml", "lakefile.lean", "lake-manifest.json", "lean-toolchain")


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def dependencies(project):
    manifest = json.loads((ROOT / project / "lake-manifest.json").read_text())
    return {(ROOT / project / p["dir"]).resolve().relative_to(ROOT)
            for p in manifest["packages"] if p["type"] == "path"}


def prose(path):
    return path.suffix.lower() == ".md" or (
        "paper" in path.parts and path.suffix.lower() in {".tex", ".pdf", ".bib"}
    )


def route(paths):
    projects = {}
    for script in sorted(ROOT.glob("*/scripts/check.sh")):
        machine = script.parent.parent.relative_to(ROOT)
        formalization = machine / "formalization"
        projects[machine.name] = formalization if (ROOT / formalization / "comparator.json").is_file() else machine
    # A missing base (including manual dispatch) or an unknown input exercises every project.
    broad = paths is None
    core = bridge = bridge_fixture = ownership = False
    fixture_dir = ROOT / CHECKS
    public_fixtures = {p.relative_to(ROOT) for pattern in ("Imports/*.lean", "Consumers/*.lean", "*.lean")
                       for p in fixture_dir.glob(pattern)}
    public_fixtures -= {CHECKS / "CryptidsRegister.lean", CHECKS / "NamespaceOwnership.lean",
                        CHECKS / "ModuleContracts.lean"}
    fixtures = set()
    machines = set()
    for path in paths or ():
        top = path.parts[0]
        if prose(path):
            continue
        if top in projects:
            machines.add(top)
        elif path.is_relative_to(PORT) or path.is_relative_to(VENDOR / "Cryptids"):
            bridge = True
        elif top in {"Turing", "Vendor", *LAKE_FILES}:
            core = True
        elif path == CHECKS / "CryptidsRegister.lean":
            # The bridge consumer can run independently of the machine proofs.
            bridge_fixture = True
        elif path in public_fixtures:
            fixtures.add(path)
        elif path.is_relative_to(CHECKS / "OwnershipFixtures") or path in {
            CHECKS / "NamespaceOwnership.lean", CHECKS / "check-namespace-ownership.sh"
        }:
            ownership = True
        else:
            broad = True
    core |= broad
    if core:
        fixtures = public_fixtures
    for machine, project in projects.items():
        deps = dependencies(project)
        if broad or (core and deps & {Path("."), VENDOR}) or (bridge and deps & {PORT, BRIDGE}):
            machines.add(machine)
    return {
        "public": core or ownership or bool(fixtures),
        "ownership": core or ownership,
        "fixtures": sorted(map(str, fixtures)),
        "bridge": core or bridge or bridge_fixture,
        "machines": [{"name": m, "project": str(projects[m])} for m in sorted(machines)],
    }


def plan(base):
    paths = None
    if re.fullmatch(r"[0-9a-f]{40}", base) and base != "0" * 40:
        exists = subprocess.run(["git", "cat-file", "-e", base + "^{commit}"], cwd=ROOT)
        if exists.returncode == 0 or subprocess.run(
            ["git", "fetch", "--no-tags", "--depth=1", "origin", base], cwd=ROOT
        ).returncode == 0:
            # PR checkout is the test merge. Include both sides of renames and deletions.
            paths = {Path(os.fsdecode(p)) for p in git("diff", "--no-renames", "--name-only",
                                                       "-z", base, "HEAD").split(b"\0") if p}
    for key, value in route(paths).items():
        print(f"{key}={json.dumps(value, separators=(',', ':'))}")


def layers(project):
    deps = dependencies(project) | {project}
    groups = {}
    if deps & {Path("."), VENDOR}:
        groups["core"] = ([Path("Turing"), VENDOR / "Foundation", *map(Path, LAKE_FILES),
                           *(VENDOR / name for name in LAKE_FILES)], [Path("."), VENDOR])
    if deps & {BRIDGE, PORT}:
        groups["bridge"] = ([PORT, VENDOR / "Cryptids"], [PORT, BRIDGE])
    if project not in {Path("."), BRIDGE}:
        machine = Path(project.parts[0])
        local = sorted(dep for dep in deps if dep.is_relative_to(machine))
        groups["machine"] = ([machine], local)
    return groups


def cache_keys(project):
    # Later layers import earlier ones. Include their keys even when the consumer source is unchanged.
    compatibility = hashlib.sha256()
    manifest = json.loads((ROOT / project / "lake-manifest.json").read_text())
    pins = sorted((p["name"], p["rev"]) for p in manifest["packages"] if p["type"] == "git")
    compatibility.update((ROOT / project / "lean-toolchain").read_bytes())
    compatibility.update(json.dumps(pins).encode())
    sources = hashlib.sha256()
    for group, (paths, packages) in layers(project).items():
        entries = git("ls-files", "--stage", "-z", "--", *map(str, paths))
        for entry in entries.split(b"\0"):
            if not entry:
                continue
            header, name = entry.split(b"\t", 1)
            p = Path(os.fsdecode(name))
            if prose(p):
                continue
            sources.update(entry + b"\0")
            # Lake rechecks Lean source bodies. A removed module, changed build data,
            # toolchain or manifest starts a fresh archive for this dependency layer.
            compatibility.update(name + b"\0")
            if p.suffix != ".lean" or p.name == "lakefile.lean":
                compatibility.update(header + b"\0")
        owner = project.parts[0] if group == "machine" else group
        prefix = f"{owner}-{compatibility.hexdigest()[:24]}-"
        print(f"{group}_prefix={prefix}")
        print(f"{group}_key={prefix}{sources.hexdigest()[:24]}")
        print(f"{group}_paths<<END")
        for package in packages:
            print(package / ".lake/build")
        print("END")


def fetch_mathlib(project):
    groups = layers(project)
    roots = []
    if "core" in groups:
        roots += [Path("Turing"), VENDOR / "Foundation", CHECKS]
    if "bridge" in groups:
        subprocess.run(["python3", str(PORT / "prepare.py")], cwd=ROOT, check=True)
        roots += [PORT / ".lake/config/prepared/Cryptids", BRIDGE / "TuringCryptids"]
    if "machine" in groups:
        roots.append(Path(project.parts[0]))
    modules = set()
    for root in roots:
        for directory, children, files in os.walk(ROOT / root):
            children[:] = [c for c in children if not c.startswith(".")]
            for filename in files:
                if filename.endswith(".lean"):
                    modules.update(module for module in source_imports((Path(directory) / filename).read_text())
                                   if module == "Mathlib" or module.startswith("Mathlib."))
    if modules:
        subprocess.run(["lake", "exe", "cache", "get", *sorted(modules)], cwd=ROOT / project, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["plan", "cache-keys", "mathlib"])
    parser.add_argument("argument")
    args = parser.parse_args()
    if args.command == "plan":
        plan(args.argument)
    elif args.command == "cache-keys":
        cache_keys(Path(args.argument))
    else:
        fetch_mathlib(Path(args.argument))
