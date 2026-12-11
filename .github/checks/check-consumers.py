"""Build independent external consumers and check their exact component closures."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from library_graph import closure, graph, imports

ROOT = Path(__file__).resolve().parents[2]
CASES = {
    "core": [("run", "Consumers/Run.lean"), ("membership", "Consumers/Membership.lean"),
             ("finite-prefix", "Imports/FiniteBeforeAX.lean"),
             ("counter-expressions", "Consumers/CounterExpressions.lean")],
    "library": [("machine", "NewMachine.lean"), ("language", "Imports/ArithmeticLanguage.lean"),
                ("weak-laws", "Imports/ArithmeticLaws.lean"),
                ("weak-transport", "Imports/WeakArithmeticTransport.lean"),
                ("finite-symbols", "Imports/FiniteSymbolData.lean"),
                ("gate-validity", "Imports/GenericGateValidity.lean"),
                ("internal-prefix", "Imports/FiniteBeforeAXInternal.lean"),
                ("presentation", "Imports/EffectivePresentation.lean"),
                ("proof-search", "Imports/ProofCompilerSearch.lean"),
                ("i3", "Imports/I3Extension.lean"), ("berkeley", "Imports/BerkeleyExtension.lean"),
                ("i0", "Imports/I0Extension.lean")],
    "bridge": [("bridge", "CryptidsRegister.lean")],
}


def check_group(work, group, dependency_cache, git_ref, selected=None):
    cases = [(name, fixture) for name, fixture in CASES[group]
             if not selected or name in selected]
    if not cases:
        return
    package_name = "TuringCryptids" if group == "bridge" else "Turing"
    subdir = "Vendor/CryptidsPort/Bridge" if group == "bridge" else "."
    library = work / "library"
    if not git_ref:
        subprocess.run(["bash", str(ROOT / "Turing/export.sh"), "--bridge" if group == "bridge" else "--library", str(library)], check=True)
    for name, fixture in cases:
        consumer = work / name
        consumer.mkdir()
        shutil.copyfile(ROOT / "lean-toolchain", consumer / "lean-toolchain")
        requirement = (f'git = "https://github.com/jamesyc/Turing.git"\nrev = "{git_ref}"\n'
                       + (f'subDir = "{subdir}"\n' if subdir != "." else "")) if git_ref else (
                           f'path = "../library/{subdir}"\n')
        (consumer / "lakefile.toml").write_text(
            f'name = "Consumer"\n\n[[require]]\nname = "{package_name}"\n{requirement}\n'
            '[[lean_lib]]\nname = "Consumer"\n')
        source = ROOT / ".github/checks" / fixture
        shutil.copyfile(source, consumer / "Consumer.lean")
        if dependency_cache:
            packages = consumer / ".lake/packages"
            packages.mkdir(parents=True)
            for dependency in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]:
                cached = dependency_cache / dependency["name"]
                if dependency["type"] == "git" and cached.is_dir():
                    (packages / cached.name).symlink_to(cached.resolve(), target_is_directory=True)
        if not git_ref:
            # Dependencies may retain builds from this exported source, but each
            # case starts without any compiled Turing component.
            shutil.rmtree(library / subdir / ".lake/build", ignore_errors=True)
            if group == "bridge":
                shutil.rmtree(library / ".lake/build", ignore_errors=True)
        env = os.environ.copy()
        env.pop("LEAN_PATH", None)
        env["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
        subprocess.run(["lake", "build", "Consumer"], cwd=consumer, env=env, check=True)
        actual_library = consumer / ".lake/packages" / package_name if git_ref else library
        edges = graph(actual_library)
        if group == "bridge":
            bridge_root = actual_library / "Vendor/CryptidsPort/Bridge"
            for path in (bridge_root / "TuringCryptids").rglob("*.lean"):
                module = ".".join(path.relative_to(bridge_root).with_suffix("").parts)
                edges[module] = set(imports(path.read_text()))
        expected = {m for m in closure(edges, imports(source.read_text()))
                    if m.startswith("Turing.")}
        build = actual_library / ".lake/build/lib/lean"
        actual = {".".join(p.relative_to(build).with_suffix("").parts)
                  for p in (build / "Turing").rglob("*.olean")}
        if actual != expected:
            raise RuntimeError(f"{group}/{name}: unexpected {sorted(actual - expected)}, "
                               f"missing {sorted(expected - actual)}")
        print(f"Verified {group}/{name}: {len(actual)} compiled Turing components.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dependency-cache", type=Path)
    parser.add_argument("--group", choices=["core", "library", "bridge", "all"], default="all")
    parser.add_argument("--git-ref", help="test the documented Git requirement at an immutable commit")
    parser.add_argument("--case", action="append", dest="cases",
                        help="run only this named consumer; may be repeated")
    args = parser.parse_args()
    if args.git_ref and not re.fullmatch(r"[0-9a-f]{40}", args.git_ref):
        parser.error("--git-ref must be a full commit SHA")
    groups = ["core", "library"] if args.group == "all" else [args.group]
    available = {name for group in groups for name, _ in CASES[group]}
    if set(args.cases or ()) - available:
        parser.error("Unknown consumer for selected groups: " +
                     ", ".join(sorted(set(args.cases) - available)))
    with tempfile.TemporaryDirectory(prefix="turing-consumers-") as tmp:
        for group in groups:
            work = Path(tmp) / group
            work.mkdir()
            check_group(work, group, args.dependency_cache, args.git_ref, args.cases)
