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
PUBLIC_GROUPS = ("minimal", "library")
CASES = {
    "minimal": [("run", "Machine/PartialRun.lean"), ("membership", "Logic/Membership.lean"),
             ("finite-prefix", "Calculus/FiniteBeforeAX.lean"),
             ("counter-expressions", "Calculus/CounterExpressions.lean"),
             ("expanded-names", "Logic/ExpandedNames.lean"),
             ("class-model-universes", "SetTheory/ClassModelUniverses.lean"),
             ("register-placement", "RegisterMachine/StorePlacement.lean"),
             ("axiom-program", "Calculus/CGB2AxiomProgram.lean"),
             ("cgb2-interpreter", "Calculus/CGB2Interpreter.lean"),
             ("cgb2-finite-execution", "Calculus/CGB2FiniteExecution.lean")],
    "library": [("machine", "Machine/NewMachine.lean"), ("language", "Arithmetic/ArithmeticLanguage.lean"),
                ("generic-compiler", "Search/GenericCompiler.lean"),
                ("weak-laws", "Arithmetic/ArithmeticLaws.lean"),
                ("weak-transport", "Arithmetic/WeakArithmeticTransport.lean"),
                ("finite-symbols", "Logic/FiniteSymbolData.lean"),
                ("finite-definability", "Logic/FiniteDefinability.lean"),
                ("gate-validity", "Calculus/GenericGateValidity.lean"),
                ("internal-prefix", "Calculus/FiniteBeforeAXInternal.lean"),
                ("presentation", "Arithmetic/EffectivePresentation.lean"),
                ("proof-search", "Logic/ProofCompilerSearch.lean"),
                ("interval-syntax", "Machine/VerifyInterval.lean"),
                ("packed-replay-tactic", "Machine/PackedReplay.lean"),
                ("coercion", "Logic/CoercionBehavior.lean"),
                ("cgb2-model-operations", "Calculus/CGB2ModelOperations.lean"),
                ("named-definability", "Arithmetic/NamedDefinability.lean"),
                ("tree-algebra-data", "Arithmetic/TreeAlgebraData.lean"),
                ("binary-universes", "SetTheory/BinaryUniverses.lean"),
                ("relative-constructible-model", "SetTheory/RelativeConstructibleModel.lean"),
                ("class-operations-universes", "SetTheory/ClassOperationsUniverses.lean"),
                ("calibration-theory", "Theory/CalibrationTheory.lean"),
                ("i3", "Theory/I3Extension.lean"), ("berkeley", "Theory/BerkeleyExtension.lean"),
                ("i0", "Theory/I0Extension.lean")],
    "bridge": [("bridge", "Bridge/CryptidsRegister.lean")],
}


PACKAGE_PATHS = """
script packagePaths do
  let workspace ← getWorkspace
  let mut paths := #[]
  for name in [`Consumer, `Turing, `TuringCryptids] do
    if let some pkg := workspace.findPackageByName? name then
      paths := paths.push #[name.toString, pkg.dir.toString, pkg.leanLibDir.toString]
  IO.println (Lean.toJson paths).compress
  return 0
"""


def expected_modules(edges, source, minimal):
    reachable = closure(edges, imports(source.read_text()))
    if minimal:
        unexpected = {m for m in reachable if m not in edges and
                      m.split(".")[0] not in {"Init", "Std", "Lean"}}
        if unexpected:
            raise ValueError(f"{source}: unexpected minimal dependencies: {sorted(unexpected)}")
    return {m for m in reachable if m.startswith("Turing.")}


def check_artifacts(consumer, source, group, name, env, edges=None):
    result = subprocess.check_output(
        ["lake", "script", "run", "packagePaths"], cwd=consumer, env=env, text=True)
    packages = {package: (Path(directory), Path(build))
                for package, directory, build in json.loads(result)}
    required = {"Consumer", "Turing"}
    if group == "bridge":
        required.add("TuringCryptids")
    if missing := required - packages.keys():
        raise RuntimeError(f"{group}/{name}: Lake workspace missing packages {sorted(missing)}")
    for package in required:
        directory, build = packages[package]
        if not directory.is_dir() or not build.is_dir():
            raise RuntimeError(f"{group}/{name}: missing source or build root for {package}: "
                               f"{directory}, {build}")
    if not (packages["Consumer"][1] / "Consumer.olean").is_file():
        raise RuntimeError(f"{group}/{name}: missing compiled consumer")
    library, build = packages["Turing"]
    if edges is None:
        edges = graph(library)
        if not edges:
            raise RuntimeError(f"{group}/{name}: no Turing source modules under {library}")
        if group == "bridge":
            bridge, _ = packages["TuringCryptids"]
            bridge_edges = {".".join(path.relative_to(bridge).with_suffix("").parts):
                            set(imports(path.read_text()))
                            for path in (bridge / "TuringCryptids").rglob("*.lean")}
            if not bridge_edges:
                raise RuntimeError(f"{group}/{name}: no bridge source modules under {bridge}")
            edges.update(bridge_edges)
    core_modules = expected_modules(edges, source, group == "minimal")
    for module in closure(edges, imports(source.read_text())):
        package = module.split(".")[0]
        if package in {"Turing", "TuringCryptids"} and (
            module not in edges or package not in packages or
            not packages[package][1].joinpath(*module.split(".")).with_suffix(".olean").is_file()
        ):
            raise RuntimeError(f"{group}/{name}: missing source or compiled module {module}")
    actual = {".".join(p.relative_to(build).with_suffix("").parts)
              for p in (build / "Turing").rglob("*.olean")}
    if not core_modules or not actual:
        raise RuntimeError(f"{group}/{name}: expected a nonempty compiled Turing closure")
    if actual != core_modules:
        raise RuntimeError(f"{group}/{name}: unexpected {sorted(actual - core_modules)}, "
                           f"missing {sorted(core_modules - actual)}")
    print(f"Verified {group}/{name}: {len(actual)} compiled Turing components.", flush=True)
    return edges


def check_group(work, cases, bridge, dependency_cache, git_ref, git_url):
    package_name = "TuringCryptids" if bridge else "Turing"
    subdir = "Vendor/CryptidsPort/Bridge" if bridge else "."
    library = work / "library"
    edges = None
    if not git_ref:
        mode = "--bridge" if bridge else "--library"
        subprocess.run(["bash", str(ROOT / "Turing/export.sh"), mode, str(library)], check=True)
    for kind, name, fixture in cases:
        consumer = work / name
        consumer.mkdir()
        shutil.copyfile(ROOT / "lean-toolchain", consumer / "lean-toolchain")
        if git_ref:
            url = git_url or "https://github.com/jamesyc/Turing.git"
            requirement = f'require {package_name} from git {json.dumps(url)} @ "{git_ref}"'
            if subdir != ".":
                requirement += f' / "{subdir}"'
        else:
            requirement = f'require {package_name} from "../library/{subdir}"'
        (consumer / "lakefile.lean").write_text(
            f'module\nimport Lake\nopen Lean Lake DSL\npackage Consumer\n'
            f'{requirement}\nlean_lib Consumer\n{PACKAGE_PATHS}')
        source = ROOT / ".github/tests" / fixture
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
            if bridge:
                shutil.rmtree(library / ".lake/build", ignore_errors=True)
        env = os.environ.copy()
        env.pop("LEAN_PATH", None)
        env.pop("LEAN_SRC_PATH", None)
        env["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
        subprocess.run(["lake", "build", "Consumer"], cwd=consumer, env=env, check=True)
        edges = check_artifacts(consumer, source, kind, name, env, edges)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dependency-cache", type=Path)
    parser.add_argument("--group", choices=["minimal", "library", "bridge", "public"], default="public")
    parser.add_argument("--git-url", help="URL for the tested Git checkout (defaults to the published repository)")
    parser.add_argument("--git-ref", help="test the documented Git requirement at an immutable commit")
    parser.add_argument("--case", action="append", dest="cases",
                        help="run only this named consumer; may be repeated")
    args = parser.parse_args()
    if args.dependency_cache is not None and not args.dependency_cache.is_dir():
        parser.error("--dependency-cache must be an existing directory")
    if args.git_ref and not re.fullmatch(r"[0-9a-f]{40}", args.git_ref):
        parser.error("--git-ref must be a full commit SHA")
    if args.git_url and not args.git_ref:
        parser.error("--git-url requires --git-ref")
    groups = PUBLIC_GROUPS if args.group == "public" else (args.group,)
    cases = [(kind, name, fixture) for kind in groups for name, fixture in CASES[kind]
             if not args.cases or name in args.cases]
    unknown = set(args.cases or ()) - {name for _, name, _ in cases}
    if unknown:
        parser.error("Unknown consumer for selected groups: " + ", ".join(sorted(unknown)))
    temp_root = Path(tempfile.gettempdir()).resolve()
    if temp_root.is_relative_to(ROOT):
        temp_root = ROOT.parent
    with tempfile.TemporaryDirectory(prefix="turing-consumers-", dir=temp_root) as tmp:
        check_group(Path(tmp), cases, args.group == "bridge", args.dependency_cache, args.git_ref, args.git_url)
