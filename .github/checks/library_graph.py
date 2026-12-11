"""Source dependency graph used by architecture and clean-consumer checks.

This describes imports, not Lean elaboration or theorem correctness. Lean builds
remain the authority for type checking.
"""
from pathlib import Path
import re

IMPORT = re.compile(
    r"^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z_][\w.]*)",
    re.MULTILINE,
)


def modules(root: Path):
    return {".".join(p.relative_to(root).with_suffix("").parts): p
            for p in (root / "Turing").rglob("*.lean")}


def graph(root: Path):
    return {name: set(IMPORT.findall(path.read_text()))
            for name, path in modules(root).items()}


def closure(edges, roots):
    pending, result = list(roots), set()
    while pending:
        name = pending.pop()
        if name in result:
            continue
        result.add(name)
        pending.extend(edges.get(name, ()))
    return result


def std_modules(edges):
    """Modules whose complete source closure uses only the Lean distribution."""
    return sorted(name for name in edges if all(
        dep in edges or dep.split(".")[0] in {"Init", "Std", "Lean"}
        for dep in closure(edges, [name])))
