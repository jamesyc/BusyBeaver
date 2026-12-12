#!/usr/bin/env python3
"""Prepare the Lean 4.36 Cryptids port from the pinned upstream sources."""
from __future__ import annotations

import argparse
import fcntl
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
from tempfile import TemporaryDirectory

PORT = Path(__file__).resolve().parent
MIRROR = PORT.parent / "Cryptids"
PROVIDER = PORT / ".lake" / "config" / "prepared"


def upstream_sources(checkout: Path | None, manifest: dict, names: list[str]) -> dict[str, bytes]:
    if checkout is None:
        return {name: (MIRROR / name).read_bytes() for name in names}
    archive = subprocess.check_output(
        ["git", "-C", str(checkout), "archive", manifest["revision"], "--", *names]
    )
    with tarfile.open(fileobj=io.BytesIO(archive), mode="r:*") as source:
        return {name: source.extractfile(name).read() for name in names}


def recipe_fingerprint() -> str:
    fingerprint = hashlib.sha256(Path(__file__).read_bytes())
    for name in ("sources.json", "lean436.patch"):
        fingerprint.update((PORT / name).read_bytes())
    for notice in sorted((PORT / "licenses").iterdir()):
        fingerprint.update(notice.read_bytes())
    return fingerprint.hexdigest()


def prepared_fingerprint(root: Path) -> str:
    inventory = {}
    for path in sorted(root.rglob("*")):
        name = path.relative_to(root).as_posix()
        if name == ".port-fingerprint":
            continue
        if path.is_symlink():
            inventory[name] = ["symlink", os.readlink(path)]
        elif path.is_dir():
            inventory[name] = ["directory"]
        elif path.is_file():
            inventory[name] = ["file", hashlib.sha256(path.read_bytes()).hexdigest()]
        else:
            raise SystemExit(f"Unexpected Cryptids provider entry: {path}")
    return hashlib.sha256(json.dumps(inventory, sort_keys=True).encode()).hexdigest()


def prepare(checkout: Path | None, destination: Path, identity: str) -> None:
    manifest = json.loads((PORT / "sources.json").read_text())
    revision = manifest["revision"]
    expected = manifest["sources"]
    sources = upstream_sources(checkout, manifest, list(expected))
    for name, digest in expected.items():
        if hashlib.sha256(sources[name]).hexdigest() != digest:
            raise SystemExit(f"{name} does not match Cryptids revision {revision}")

    destination.parent.mkdir(parents=True, exist_ok=True)
    with destination.with_suffix(".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        stamp = destination / ".port-fingerprint"
        if destination.exists() and not stamp.is_file():
            raise SystemExit(f"Refusing to replace an unrecognized directory: {destination}")
        if stamp.is_file() and stamp.read_text() == identity + prepared_fingerprint(destination) + "\n":
            print(f"Cryptids {revision} provider ready at {destination}")
            return
        with TemporaryDirectory(dir=destination.parent) as storage:
            work = Path(storage)
            stage = work / "provider"
            stage.mkdir()
            for name, data in sources.items():
                target = stage / name
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)
            git_env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
            git_env["GIT_CEILING_DIRECTORIES"] = str(work)
            subprocess.run(
                ["git", "apply", "--whitespace=nowarn", str(PORT / "lean436.patch")],
                cwd=stage, check=True,
                env=git_env,
            )
            shutil.copytree(PORT / "licenses", stage / "licenses")
            (stage / stamp.name).write_text(identity + prepared_fingerprint(stage) + "\n")
            previous = work / "previous"
            if destination.exists():
                destination.rename(previous)
            try:
                stage.rename(destination)
            except OSError:
                if previous.exists():
                    previous.rename(destination)
                raise
    print(f"Cryptids {revision} provider prepared at {destination}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--upstream", type=Path, default=os.environ.get("CRYPTIDS_UPSTREAM"),
        help="Git checkout containing the pinned commit (also CRYPTIDS_UPSTREAM)",
    )
    parser.add_argument("--output", type=Path, default=PROVIDER, help="destination for the materialized package")
    parser.add_argument("--expected-recipe", help=argparse.SUPPRESS)
    parser.add_argument("--recipe-fingerprint", action="store_true", help="print the port recipe fingerprint")
    args = parser.parse_args()
    recipe = recipe_fingerprint()
    if args.recipe_fingerprint:
        print(recipe)
    else:
        if args.expected_recipe is not None and args.expected_recipe != recipe:
            raise SystemExit("Update the recipe fingerprint in Vendor/CryptidsPort/lakefile.lean")
        prepare(args.upstream, args.output.resolve(), recipe + "\n")
