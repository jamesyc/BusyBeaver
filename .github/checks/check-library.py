"""Check every component's source imports and layer contract; no curated facade."""
import argparse
from collections import deque
from fnmatch import fnmatchcase
import json
import os
from pathlib import Path
import re

from library_graph import closure, graph, imports, modules, source_code

ROOT = Path(__file__).resolve().parents[2]


def matches(name, patterns):
    return any(fnmatchcase(name, pattern) for pattern in patterns)


def path_to(edges, start, finish):
    queue, seen = deque([(start, [start])]), set()
    while queue:
        node, path = queue.popleft()
        if node == finish:
            return " -> ".join(path)
        if node not in seen:
            seen.add(node)
            queue.extend((dep, path + [dep]) for dep in sorted(edges.get(node, ())))
    return f"{start} -> {finish}"


def caller_import_errors(root, available):
    """Reject stale component imports even if an old .olean still exists.

    This also works in source exports without Git metadata. The library's own
    imports are already checked through its graph; here we inspect consumers,
    fixtures, bridges, and machine projects against the same maintained sources.
    """
    errors = []
    for directory, children, names in os.walk(root):
        children[:] = [name for name in children
                       if name not in {".git", ".lake", "__pycache__"}
                       and Path(directory) / name != root / "Turing"]
        for name in names:
            if not name.endswith(".lean"):
                continue
            path = Path(directory) / name
            text = path.read_text()
            if "Turing" not in text:
                continue
            for dep in imports(text):
                if (dep == "Turing" or dep.startswith("Turing.")) and dep not in available:
                    errors.append(f"{path.relative_to(root)}: missing component {dep}")
    return errors


def check(root):
    paths, edges = modules(root), graph(root)
    policy = json.loads((ROOT / ".github/checks/import-layers.json").read_text())
    errors = []
    for name, deps in sorted(edges.items()):
        if re.search(r"\bimport\s+all\b", source_code(paths[name].read_text())):
            errors.append(f"{name}: cross-module private imports are not a component contract")
        for dep in sorted(deps):
            if dep.startswith("Turing."):
                if dep not in paths:
                    errors.append(f"{name}: missing component {dep}")
            elif dep.split(".")[0] not in policy["external_roots"]:
                errors.append(f"{name}: unsupported core dependency {dep}")
        for rule in policy["rules"]:
            if not matches(name, rule["from"]) or matches(name, rule.get("except", [])):
                continue
            candidates = closure(edges, deps) if rule["transitive"] else deps
            for dep in sorted(candidates):
                if matches(dep, rule["forbid"]):
                    errors.append(f"{rule['name']}: {path_to(edges, name, dep)}")
    active, complete = set(), set()

    def visit(name, path):
        if name in active:
            errors.append("Cyclic import: " + " -> ".join(path + [name]))
            return
        if name in complete or name not in edges:
            return
        active.add(name)
        for dep in sorted(edges[name]):
            visit(dep, path + [name])
        active.remove(name)
        complete.add(name)

    for name in sorted(edges):
        visit(name, [])
    errors.extend(caller_import_errors(root, paths))
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"Checked import contracts for all {len(paths)} components.")
    print("Verified that all caller imports resolve to maintained Turing sources.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    check(parser.parse_args().root)
