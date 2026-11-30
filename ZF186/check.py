"""Verify ZF186 sources, or validate Lean's reported axioms with --audit."""

import argparse
from collections import deque
from hashlib import sha256
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
THEOREMS = ["PalomarZF186.exact186Claim", "PalomarZF186.nonhalting_of_consistent"]
MACHINE_SHA256 = "1a4fbcd42d16ca24e09240cf4b06387b491a167304666c4c35a8efc0bcc0e097"
SKIP = re.compile(r'/\-|--[^\n]*|"(?:[^"\\]|\\.)*"')
BLOCK = re.compile(r'/\-|-/')
IMPORT = re.compile(r"^(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([^\n]+)", re.M)
FORBIDDEN = re.compile(r"\b(?:sorry|admit|sorryAx|native_decide|ofReduceBool)\b|"
                       r"^\s*(?:(?:public|private|protected)\s+)*axiom\s", re.M)


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def code_only(text):
    """Mask comments (including nested ones) and strings for lexical checks."""
    parts, pos = [], 0
    while match := SKIP.search(text, pos):
        parts.append(text[pos:match.start()])
        end = match.end()
        if match[0] == "/-":
            depth = 1
            while depth:
                token = BLOCK.search(text, end)
                require(token is not None, "Unterminated Lean block comment")
                depth += 1 if token[0] == "/-" else -1
                end = token.end()
        parts.append(" " + "\n" * text[match.start():end].count("\n"))
        pos = end
    parts.append(text[pos:])
    return "".join(parts)


DECODER_ROOT = 105
HALT = 186
CENTER = 38
WIDTH = 47
STARTUP_STEPS = 86_524

def load_table(path):
    raw = path.read_bytes()
    require(sha256(raw).hexdigest() == MACHINE_SHA256, "ZF186 machine bytes changed")
    table = []
    for i, line in enumerate(raw.splitlines()):
        q, bit, written, direction, next_q = line.split()
        require((int(q), int(bit)) == divmod(i, 2), f"Invalid transition key on row {i}")
        require(written in (b"0", b"1") and direction in (b"R", b"L"),
                f"Invalid action on row {i}")
        table.append((int(written), 1 if direction == b"R" else -1, int(next_q)))
    require(len(table) == 2 * HALT, "Unexpected number of transition rows")
    return table

def blank_checkpoint(table):
    cells = set()
    state = position = 0
    for _ in range(STARTUP_STEPS):
        bit, movement, state = table[2 * state + (position in cells)]
        (cells.add if bit else cells.discard)(position)
        position += movement
    left = position - CENTER
    window = sum(1 << i for i in range(WIDTH) if left + i in cells)
    return state, position, window

def decode_window(table, bits):
    def run(state, position, tape):
        for step in range(1, 201):
            if not 0 <= position < WIDTH:
                raise ValueError(f"Left the window at {(state, position)}")
            read = (tape >> position) & 1
            write, movement, state = table[2 * state + read]
            tape = (tape & ~(1 << position)) | (write << position)
            position += movement
            if state == HALT or (state == DECODER_ROOT and position == CENTER) or position == -1:
                return state, position, tape, step
        raise ValueError("Window run did not reach a boundary")

    state, position, tape, steps = run(DECODER_ROOT, CENTER, bits)
    if state == HALT:
        return ('halt',), (steps,)
    if state == DECODER_ROOT:
        require(position == CENTER, "Decoder returned to the root at the wrong position")
        return ('jump', tape), (steps,)
    require(position == -1 and tape & 1, "Invalid register-selector boundary")
    if 9 <= state <= 17:
        q, h, successor, returned = run(28, 1, tape)
        require((q, h) == (DECODER_ROOT, CENTER), "Invalid increment return")
        return ('inc', state - 9, successor), (steps, returned)
    require(19 <= state <= 27, f"Unexpected register selector {state}")
    q, h, zero, zero_steps = run(29, 1, tape)
    require((q, h) == (DECODER_ROOT, CENTER), "Invalid zero-decrement return")
    q, h, pos, pos_steps = run(28, 1, tape)
    require((q, h) == (DECODER_ROOT, CENTER), "Invalid positive-decrement return")
    return ('dec', state - 19, zero, pos), (steps, zero_steps, pos_steps)

def recover(table, start):
    pending = deque([start])
    graph = {}
    max_steps = 0
    while pending:
        window = pending.popleft()
        if window in graph:
            continue
        require(window >> 39 == 0b01111110, f"Invalid decoder window {window:#x}")
        row, steps = decode_window(table, window)
        graph[window] = row
        max_steps = max(max_steps, *steps)
        if row[0] == 'jump':
            pending.append(row[1])
        elif row[0] in ('inc', 'dec'):
            pending.extend(row[2:])
    return graph, max_steps


NATIVE_TO_PHYSICAL = (7, 8, 2, 4, 1, 3, 0, 5, 6)

def expand(windows):
    words = sorted(windows, reverse=True)
    index = {window: i for i, window in enumerate(words)}
    native_register = {slot: i for i, slot in enumerate(NATIVE_TO_PHYSICAL)}
    rows = []
    for window in words:
        match windows[window]:
            case ['halt']:
                rows.append(('halt',))
            case ['jump', target]:
                rows.append(('jump', index[target]))
            case [op, slot, *targets] if op in ('inc', 'dec'):
                rows.append((op, native_register[slot], *(index[t] for t in targets)))
            case row:
                raise ValueError(row)

    origins, short_loops = [], set()
    offset = 0
    for site, row in enumerate(rows):
        origins.append(offset)
        offset += 1
        if (row[0] == 'inc' and row[2] != site + 1) or (row[0] == 'dec' and row[3] == site):
            short_loops.add(site)
            offset += 1

    native = []
    for site, row in enumerate(rows):
        match row:
            case ('halt',):
                native.append(['halt'])
            case ('jump', target):
                native.append(['jump', origins[target]])
            case ('inc', r, target):
                native.append(['inc', r, origins[site] + 1 if site in short_loops else origins[target]])
                if site in short_loops:
                    native.append(['jump', origins[target]])
            case ('dec', r, zero, pos):
                native.append(['dec', r, origins[zero], origins[site] + 1 if site in short_loops else origins[pos]])
                if site in short_loops:
                    native.append(['jump', origins[pos]])

    def skip(site):
        for _ in range(4):
            if rows[site][0] != 'jump':
                return site
            site = rows[site][1]
        raise ValueError("unconditional jump chain")
    alignment = []
    for site, row in enumerate(rows):
        alignment.append(skip(site))
        if site in short_loops:
            alignment.append(skip(row[-1]))
    return words, native, alignment


def paged(element, values):
    parts=[]
    for page,start in enumerate(range(0,len(values),64)):
        entries=values[start:start+64]
        lines=[', '.join(entries[i:i+4]) for i in range(0,len(entries),4)]
        parts.append(f"def page{page} : List {element} := [\n  "+',\n  '.join(lines)+"]\n")
    names=[f"page{i}" for i in range(len(parts))]
    parent=[', '.join(names[i:i+8]) for i in range(0,len(names),8)]
    return '\n'.join(parts)+f'\ndef pages : List (List {element}) := [\n  '+',\n  '.join(parent)+']\n'

def module(imp,namespace,body):
    return f'module\npublic import {imp}\n@[expose] public section\n\nnamespace {namespace}\n\n{body}\nend {namespace}\n'

def instruction(row):
    op,*args=row
    return '.'+' '.join([op,*map(str,args)])

def packed_startup(table):
    state=left=right=0
    checkpoints=[]
    for count in range(1,STARTUP_STEPS+1):
        write,move,state=table[2*state+(right&1)]
        if move==1: left,right=(left<<1)|write,right>>1
        else: left,right=left>>1,((right>>1)<<2)|(write<<1)|(left&1)
        if count % 8000 == 0 or count == STARTUP_STEPS:
            checkpoints.append((state,left,right))
    return checkpoints


def check_table(project, table):
    def row_text(row):
        write, direction, target = row
        return f"some ({'true' if write else 'false'}, {'true' if direction == 1 else 'false'}, {target})"

    rows = [f"  ({row_text(table[i])}, {row_text(table[i+1])})"
            for i in range(0, len(table), 2)]
    expected = "\n" + ",\n".join(rows) + "\n"
    for suffix in ("Challenge.lean", "Palomar/HistoryDefinition.lean"):
        path = project / "ProofSources/ZF186" / suffix
        match = re.search(r"def literalRows : List \(Row × Row\) := \[([^\]]*)\]", path.read_text())
        if match is None or match[1] != expected:
            raise SystemExit(f"Literal rows differ in {path.relative_to(project)}")

    paper = project / "paper/zf186.tex"
    if paper.is_file():
        def paper_fields(row):
            write, direction, target = row
            return f"{{{write}}}{{{'R' if direction == 1 else 'L'}}}{{{target}}}"

        entries = re.findall(r"\\MachineState(\{\d+\}(?:\{[01]\}\{[LR]\}\{\d+\}){2})",
                             paper.read_text())
        expected_entries = [f"{{{i // 2}}}{paper_fields(table[i])}{paper_fields(table[i + 1])}"
                            for i in range(0, len(table), 2)]
        require(sorted(entries) == sorted(expected_entries), "Paper appendix differs from the literal table")


def check_generated(path, expected):
    if path.read_text() != expected:
        raise SystemExit(f"Recovered data differs from {path.name}")


def source_data(graph, words, native_program, alignment):
    indices = {word: i for i, word in enumerate(words)}
    sites = []
    for word in words:
        address = ''.join('0' if word & (1 << j) else '1'
                          for j in range(CENTER, -1, -1)).rstrip('0')
        op, *args = graph[word]
        if op == 'jump':
            args = [indices[args[0]]]
        elif op in ('inc', 'dec'):
            args = [args[0], *(indices[target] for target in args[1:])]
        sites.append([address, [op, *args]])
    return {
        "sites": sites,
        "native_program": native_program,
        "native_to_site": alignment,
        "native_to_physical": list(NATIVE_TO_PHYSICAL),
    }


def check_source_data(path, recovered):
    recorded = json.loads(path.read_bytes())
    require(isinstance(recorded, dict) and recorded.keys() == recovered.keys(),
            "Unexpected fields in data/source.json")
    for field, value in recovered.items():
        # JSON comparison distinguishes boolean and floating-point values from integers.
        require(json.dumps(recorded[field]) == json.dumps(value),
                f"Recovered {field} differs from data/source.json")


def check_machine():
    project = ROOT
    table = load_table(project / "data/zf186.tm")
    check_table(project, table)
    q, head, start = blank_checkpoint(table)
    require(q == DECODER_ROOT, "The blank run did not reach the decoder root")
    graph, longest = recover(table, start)
    words, rows, alignment = expand(graph)
    require(len(words) == 3393 and len(rows) == 4363 and words.index(start) == 22,
            "Unexpected recovered program dimensions or startup address")
    recovered = source_data(graph, words, rows, alignment)
    check_source_data(project / "data/source.json", recovered)

    paths = []
    for address, row in recovered["sites"]:
        encoded = (1 << len(address)) | sum((bit == '1') << j for j, bit in enumerate(address))
        paths.append(f'({encoded:#x}, some ({instruction(row)}))')

    src=project/'ProofSources/ZF186'
    check_generated(src/'Machine/Decoder/SourceData.lean', module(
        'ZF192Support.Machine.RegisterProgram.Definitions','M186.Paths',
        'open RegisterMachine.Source\n\nabbrev Entry := Nat × Option Instruction\n\n'+paged('Entry',paths)+
        f'\ndef siteCount : Nat := {len(words)}\n'))
    inv=[NATIVE_TO_PHYSICAL.index(i) for i in range(9)]
    check_generated(src/'Machine/Control/Data.lean', module(
        'Std','M186.Control',paged('Nat',list(map(str,alignment)))+
        '\ndef align (pc : Nat) : Nat := (pages.getD (pc / 64) []).getD (pc % 64) 0\n'
        f'\ndef compilerSlot (i : Fin 9) : Fin 9 := ({inv} : List (Fin 9)).getD i.val 0\n'
        f'def machineSlot (i : Fin 9) : Fin 9 := ({list(NATIVE_TO_PHYSICAL)} : List (Fin 9)).getD i.val 0\n'))
    path=project/'Support/ZF192Support/Machine/RegisterProgram/Instructions.lean'
    check_generated(path, module('ZF192Support.Machine.RegisterProgram.Definitions','RegisterMachine.Source',
        paged('Instruction',[instruction(row) for row in rows])+
        '\ndef programSize : Nat := 4363\n'
        'def program (i : Nat) : Option Instruction := (pages.getD (i / 64) [])[i % 64]?\n'))
    check_generated(src/'Machine/Startup/Checkpoints.lean', module('ZF186.Machine.Startup.Replay','M186.Startup',
        '\n'.join(f'def checkpoint{i} : Packed := ({q}, {l:#x}, {r:#x})'
                  for i,(q,l,r) in enumerate(packed_startup(table),1))+'\n'))

    print(f"{len(words):,} decoder windows and {len(rows):,} native rows match data/source.json and the Lean certificates")
    print(f"Blank checkpoint at step {STARTUP_STEPS:,} with head {head}; longest decoder segment {longest}")


def check_comparator():
    config = json.loads((ROOT / "comparator.json").read_text())
    require(config["challenge_module"] == "ZF186.Challenge" and
            config["solution_module"] == "ZF186.Solution", "Unexpected Comparator modules")
    require(config["theorem_names"] == THEOREMS, "Compared declarations changed")
    require(set(config["permitted_axioms"]) == AXIOMS, "Unexpected permitted axioms")


def check_vendor():
    copies = json.loads((ROOT / "provenance/FOUNDATION_FROM_PA196.json").read_text())["files"]
    patches = json.loads((ROOT / "provenance/FOUNDATION_PATCHES.json").read_text())
    recorded = copies | {name: patch["patched_sha256"] for name, patch in patches.items()}
    for name, digest in recorded.items():
        source = ROOT / "Vendor" / name
        require(source.is_file() and sha256(source.read_bytes()).hexdigest() == digest,
                f"Foundation source hash mismatch: {name}")


def check_pins():
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    for package in manifest["packages"]:
        require(package["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", package["rev"]) and
                re.fullmatch(r"https://github\.com/[\w.-]+/[\w.-]+", package["url"]),
                f"Unexpected external dependency: {package['name']}")


def preflight():
    paths = {}
    for directory in ("ProofSources", "Support", "Vendor"):
        for path in (ROOT / directory).rglob("*.lean"):
            name = ".".join(path.relative_to(ROOT / directory).with_suffix("").parts)
            require(name not in paths, f"Duplicate module: {name}")
            paths[name] = path
    paths["Audit"] = ROOT / "Audit.lean"
    imports, owned_lines = {}, 0
    for name, path in paths.items():
        require(not path.is_symlink(), f"Lean symlink: {path}")
        raw = path.read_bytes()
        lines = raw.splitlines()
        if not path.is_relative_to(ROOT / "Vendor"):
            owned_lines += len(lines)
        require(len(lines) <= 10_000, f"Over 10,000 lines: {path}")
        code = code_only(raw.decode())
        require(re.match(r"\s*module\b", code), f"Missing module header: {path}")
        imports[name] = [i for line in IMPORT.findall(code) for i in line.split()]
        markers = FORBIDDEN.findall(code)
        require(markers == (["sorry", "sorry"] if name == "ZF186.Challenge" else []),
                f"Unexpected proof escape in {path}: {markers}")
    challenge = paths["ZF186.Challenge"].read_bytes()
    require(len(challenge) <= 100 * 1024 and len(challenge.splitlines()) <= 1_000,
            "Challenge exceeds Palomar limits")
    require(imports["ZF186.Challenge"] == ["Std"], "Unexpected Challenge imports")
    visited, todo = set(), ["ZF186.Solution"]
    while todo:
        name = todo.pop()
        if name in visited:
            continue
        visited.add(name)
        if name in imports:
            todo.extend(imports[name])
        else:
            require(name.split(".")[0] in {"Mathlib", "Std", "Lean", "Init", "Aesop"},
                    f"Unresolved import: {name}")
    require("ZF186.Challenge" not in visited, "Solution imports the Challenge placeholder")
    check_pins()
    check_vendor()
    check_machine()
    print(f"PASS: {len(paths)} Lean files scanned, {owned_lines:,} project Lean lines, "
          f"{len(visited & paths.keys())} local Solution imports.")
    print("PASS: the two deliberate proof holes are confined to the standalone Challenge.")


def audit(path):
    expected = set(re.findall(r"^#print axioms (\S+)$", (ROOT / "Audit.lean").read_text(), re.M))
    require(set(THEOREMS) <= expected, "Audit omits a compared theorem")
    reported = {}
    for match in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|"
                             r"does not depend on any axioms)", path.read_text()):
        name, axioms = match.groups()
        require(name not in reported, f"Duplicate axiom report for {name}")
        reported[name] = {item.strip() for item in axioms.split(",")} if axioms else set()
    require(expected == reported.keys(),
            f"Missing or unexpected audit declarations: {sorted(expected ^ reported.keys())}")
    for name, axioms in reported.items():
        require(axioms <= AXIOMS, f"{name} uses forbidden axioms: {sorted(axioms - AXIOMS)}")
    print(f"Axiom audit passed for {len(reported)} declarations.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", type=Path, help="check the output of Lean's axiom audit")
    args = parser.parse_args()
    check_comparator()
    if args.audit is None:
        preflight()
    else:
        audit(args.audit)
