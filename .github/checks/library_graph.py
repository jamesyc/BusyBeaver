"""Source dependency graph used by architecture and clean-consumer checks.

This describes imports, not Lean elaboration or theorem correctness. Lean builds
remain the authority for type checking.
"""
from pathlib import Path
import re

_IMPORT = re.compile(
    r"^[ \t]*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?"
    r"([A-Za-z_][\w'.]*(?:«[^»]+»[\w'.]*)*)",
    re.MULTILINE,
)
_RAW_STRING = re.compile(r'r(#+)"')


def source_code(source: str) -> str:
    """Mask comments and strings, preserving offsets and line breaks.

    Lean block comments nest. Import-like text in docstrings, regular strings,
    and raw strings is not an edge in the module graph. This scanner intentionally
    does not try to parse declarations; Lean remains the type-checking authority.
    """
    chars = list(source)
    i, size = 0, len(source)

    def mask(start, stop):
        for j in range(start, stop):
            if chars[j] not in "\r\n":
                chars[j] = " "

    while i < size:
        start = i
        if source.startswith("--", i):
            end = source.find("\n", i)
            i = size if end < 0 else end
        elif source.startswith("/-", i):
            depth, i = 1, i + 2
            while i < size and depth:
                if source.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif source.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            if depth:
                raise ValueError("unterminated Lean block comment")
        else:
            raw = _RAW_STRING.match(source, i) if source[i] == "r" else None
            if raw:
                ending = '"' + raw.group(1)
                end = source.find(ending, i + len(raw.group(0)))
                if end < 0:
                    raise ValueError("unterminated Lean raw string")
                i = end + len(ending)
            elif source[i] == '"':
                i += 1
                while i < size:
                    if source[i] == "\\":
                        i += 2
                    elif source[i] == '"':
                        i += 1
                        break
                    else:
                        i += 1
                else:
                    raise ValueError("unterminated Lean string")
            else:
                i += 1
                continue
        mask(start, i)
    return "".join(chars)


def imports(source: str) -> list[str]:
    return _IMPORT.findall(source_code(source))


def modules(root: Path):
    return {".".join(p.relative_to(root).with_suffix("").parts): p
            for p in (root / "Turing").rglob("*.lean")}


def graph(root: Path):
    return {name: set(imports(path.read_text()))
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
