"""Build the public walkthrough in a clean Lake project that requires the exported library."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from library_graph import IMPORT, closure, graph

ROOT = Path(__file__).resolve().parents[2]


def check(work, dependency_cache):
    library = work / "library"
    subprocess.run(["bash", str(ROOT / "Turing/export.sh"), "--library", str(library)], check=True)
    consumer = work / "consumer"
    consumer.mkdir()
    shutil.copyfile(library / "lean-toolchain", consumer / "lean-toolchain")
    (consumer / "lakefile.toml").write_text(
        'name = "Consumer"\n\n[[require]]\nname = "Turing"\npath = "../library"\n\n'
        '[[lean_lib]]\nname = "Consumer"\n'
    )
    walkthrough = library / ".github/checks/NewMachine.lean"
    shutil.copyfile(walkthrough, consumer / "Consumer.lean")
    if dependency_cache:
        packages = consumer / ".lake/packages"
        packages.mkdir(parents=True)
        manifest = json.loads((library / "lake-manifest.json").read_text())
        for package in manifest["packages"]:
            source = dependency_cache / package["name"]
            if package["type"] == "git" and source.is_dir():
                (packages / source.name).symlink_to(source.resolve(), target_is_directory=True)

    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
    subprocess.run(["lake", "build", "Consumer"], cwd=consumer, env=env, check=True)

    imports = IMPORT.findall(walkthrough.read_text())
    expected = {m for m in closure(graph(library), imports) if m.startswith("Turing.")}
    build = library / ".lake/build/lib/lean"
    actual = {".".join(p.relative_to(build).with_suffix("").parts)
              for p in (build / "Turing").rglob("*.olean")}
    if actual != expected:
        raise RuntimeError(f"unexpected modules: {sorted(actual - expected)}, missing: {sorted(expected - actual)}")
    print(f"Verified external consumer with {len(actual)} Turing modules.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dependency-cache", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="turing-consumer-") as tmp:
        check(Path(tmp), args.dependency_cache)
