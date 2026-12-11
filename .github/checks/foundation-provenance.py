"""Record every maintained Foundation source against its pinned upstream tree."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def manifest(upstream_checkout=None):
    original = json.loads((ROOT / "Vendor/FOUNDATION_UPSTREAM_PROVENANCE.json").read_text())
    tree = json.loads((ROOT / "Vendor/FOUNDATION_UPSTREAM_TREE.json").read_text())
    upstream = {entry["path"]: entry["sha"] for entry in tree["tree"] if entry["type"] == "blob"}
    if upstream_checkout:
        resolved = subprocess.check_output(
            ["git", "-C", str(upstream_checkout), "rev-parse", original["commit"] + "^{commit}"],
            text=True).strip()
        if resolved != original["commit"]:
            raise RuntimeError("The supplied upstream checkout does not contain the pinned commit")
    sources = {}
    for path in sorted((ROOT / "Vendor/Foundation").rglob("*.lean")):
        data = path.read_bytes()
        name = str(path.relative_to(ROOT / "Vendor"))
        blob = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        upstream_blob = upstream.get(name)
        if upstream_checkout and upstream_blob:
            actual = subprocess.check_output(
                ["git", "-C", str(upstream_checkout), "rev-parse", original["commit"] + ":" + name],
                text=True).strip()
            if actual != upstream_blob:
                raise RuntimeError(f"Historical upstream tree does not match the pin: {name}")
        sources[name] = {"sha256": hashlib.sha256(data).hexdigest(), "git_blob": blob,
                         "upstream_blob": upstream_blob,
                         "status": "unchanged" if blob == upstream_blob else
                                   "modified" if upstream_blob else "added"}
    return {"format": 1, "upstream_repository": original["repository"],
            "upstream_commit": original["commit"],
            "license_sha256": hashlib.sha256((ROOT / "Vendor/FOUNDATION_LICENSE").read_bytes()).hexdigest(),
            "sources": sources}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--upstream-checkout", type=Path,
                        help="also verify recorded upstream blobs against this Git checkout")
    args = parser.parse_args()
    contents = json.dumps(manifest(args.upstream_checkout), indent=2, sort_keys=True) + "\n"
    target = ROOT / "Vendor/FOUNDATION_CURRENT_PROVENANCE.json"
    if args.check:
        if not target.is_file() or target.read_text() != contents:
            raise SystemExit("Foundation provenance is stale; run .github/checks/foundation-provenance.py")
    else:
        target.write_text(contents)
    print("Verified current Foundation source and license hashes.")
