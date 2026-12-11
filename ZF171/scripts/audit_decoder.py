#!/usr/bin/env python3
"""Replay the literal ZF171 decoder windows with Python 3.10+.

To also recompute LEAN_GRAPH_DIGEST from the compiled Lean definitions, run
the following command from the project root after building:

    (cd formalization && lake env lean --run ../scripts/DecoderGraph.lean) | sha256sum
"""
import argparse
import hashlib
import re
from pathlib import Path

from check_table import SHA256

ROOT = Path(__file__).resolve().parents[1]
GUARD = (0, 1, 1, 1, 1, 1, 1, 0)
BOOT_REGS = (3, 6, 2, 0, 0, 0, 0, 0, 0)
LEAN_GRAPH_DIGEST = "96224e55f1efbdd3d573ab12b9042b5ad5423ed256726906188047c45099bac9"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def load_table(file, expected_hash, states):
    raw = file.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == expected_hash, f"unexpected table digest for {file}")
    return parse_table(raw, states)


def parse_table(raw, states):
    def cell(token):
        if token == "---":
            return None
        m = re.fullmatch(r"([01])([LR])(0|[1-9][0-9]*)", token)
        require(m and int(m[3]) < states, f"invalid cell {token}")
        return int(m[1]), (1 if m[2] == "R" else -1), int(m[3])
    rows = [[cell(tok) for tok in line.split()] for line in raw.decode().splitlines()]
    require(len(rows) == states and all(len(row) == 2 for row in rows), "invalid dimensions")
    return rows


def logical_sites(tree):
    nodes = []
    decl = r"^def registerNode_(\d+) : ProgramTree registerCount := (.+)$"
    for number, body in re.findall(decl, tree.read_text(), re.MULTILINE):
        require(int(number) == len(nodes), "out-of-order DAG")
        if body.startswith(".node "):
            n, l, r = map(int, re.findall(r"\d+", body))
            leaves = [(prefix + path, op) for prefix, node in (("0", l), ("1", r))
                      for path, op in nodes[node]]
            require(len(leaves) == n, "wrong cached leaf count")
        else:
            require(body.startswith(".leaf "), "unknown node")
            leaves = [("", body.removeprefix(".leaf ").strip("()"))]
        nodes.append(leaves)
    require(len(nodes[-1]) == 2626, "wrong logical program length")
    return nodes[-1]


def load_overrides(model):
    text = model.read_text().split("def path (pc :", 1)[1].split("| _ => registerSitePath pc", 1)[0]
    return {int(pc): "".join("1" if b == "true" else "0" for b in bits.split(", "))
            for pc, bits in re.findall(r"\| (\d+) => \[((?:true|false|, )+)\]", text)}


def window(path, cells=40):
    bits = tuple(1 - int(d) for d in path)
    require(0 < len(bits) <= cells, "path too long")
    return (bits + (1,) * (cells - len(bits)))[::-1] + GUARD


def walk(table, cells, state, head, stop):
    data = list(cells)
    for steps in range(171):
        if steps and stop(state, head):
            return state, tuple(data)
        require(0 <= head < len(data), "decoder left its finite window")
        trans = table[state][data[head]]
        if trans is None:
            return None, tuple(data)
        w, d, state = trans
        data[head] = w
        head += d
    raise ValueError("decoder fuel exhausted")


def decode(table, sites, overrides):
    windows = [window(overrides.get(i, path)) for i, (path, _) in enumerate(sites)]
    pc_of = {t: pc for pc, t in enumerate(windows)}
    require(len(pc_of) == len(sites), "duplicate addresses")
    graph = []
    for pc, (path, op) in enumerate(sites):
        previous, previous_op = sites[pc - 1]
        # A right-sibling continue after a decrement implements the entire CLR step when
        # inlined. Continue past the intervening root visit to the arithmetic selector.
        is_clear = (pc > 0 and op == ".continueTo 1" and previous_op.startswith(".dec ")
                    and previous == path[:-1] + "0" and path.endswith("1"))
        is_jump = op.startswith((".jmp", ".breakTo", ".continueTo")) and not is_clear
        if is_jump or op == ".halt":
            state, out = walk(table, windows[pc], 106, 39, lambda s, h: s == 106 and h == 39)
            if op == ".halt":
                require(state is None, f"site {pc} expected halt")
                instr = ("H",)
            else:
                require(state == 106, f"site {pc} expected jump")
                instr = ("J", pc_of[out])
        else:
            q, gate = walk(table, windows[pc], 106, 39, lambda _, h: h == 0)
            require(gate[0] == 1, f"site {pc} has no gate marker")
            def back(state):
                ret, out = walk(table, gate, state, 1, lambda s, h: s == 106 and h == 39)
                require(ret == 106, f"site {pc} failed to return")
                return pc_of[out]
            if q in range(8, 17):
                instr = ("I", q - 8, back(27))
            else:
                require(q in range(18, 27), f"site {pc} has invalid selector {q}")
                instr = ("D", q - 18, back(27), back(28))  # nonzero then zero
        graph.append(instr)
    return graph


def boot(table, n):
    ones = set()
    q = h = 0
    for step in range(n):
        trans = table[q][int(h in ones)]
        require(trans is not None, f"halt at boot step {step}")
        w, d, q = trans
        if w:
            ones.add(h)
        else:
            ones.discard(h)
        h += d
    return q, h, ones


def register_frame(path, head, cells, registers):
    """The control word includes the scanned cell. Two zeros precede the unary file."""
    expected = {head + i + 1 - cells for i, bit in enumerate(window(path, cells)) if bit}
    pos = head - cells - 2
    for register in registers:
        for _ in range(register + 1):
            expected.add(pos)
            pos -= 1
        pos -= 1
    return expected


def run_prefix(graph):
    regs = list(BOOT_REGS)
    pc = 12
    for step in range(206):
        if pc == 21 and regs == [0, 0, 0, 0, 0, 0, 2, 0, 0]:
            return step
        op, *args = graph[pc]
        if op == "J":
            pc, = args
        elif op == "I":
            r, pc = args
            regs[r] += 1
        elif op == "D":
            r, nz, z = args
            pc = nz if regs[r] else z
            regs[r] = max(0, regs[r] - 1)
        else:
            raise ValueError("unexpected halt during bootstrap")
    raise ValueError("canonical state not reached")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=ROOT, type=Path, help="path to the extracted project")
    root = parser.parse_args().root
    src = root / "formalization" / "ZF171"
    sites = logical_sites(src / "VM" / "TreeData.lean")
    overrides = load_overrides(src / "Verification" / "Model.lean")
    tm = load_table(root / "data/zf171.tm", SHA256, 171)
    graph = decode(tm, sites, overrides)
    dump = "".join(" ".join(map(str, row)) + "\n" for row in graph).encode()
    require(hashlib.sha256(dump).hexdigest() == LEAN_GRAPH_DIGEST, "differs from Lean's inline program")
    require(set(overrides) == {22, 23, 24, 25, 27}, "unexpected override set")
    state, head, tape = boot(tm, 7358)
    require((state, head, len(tape)) == (106, -8, 64), "unexpected boot configuration")
    require(tape == register_frame(sites[12][0], head, 40, BOOT_REGS), "boot does not encode the initial registers")
    require(run_prefix(graph) == 205, "incorrect register bootstrap")
    entry_tape = register_frame("10000", -8, 181, (0, 0, 0, 0, 0, 0, 2, 0, 0))
    require(len(entry_tape) == 197 and boot(tm, 72604) == (106, -8, entry_tape), "unexpected enumerator entry tape")
    print(f"{len(graph)} decoder sites match Lean graph SHA-256 {LEAN_GRAPH_DIGEST}.")
    print("Boot frame after 7358 transitions: state 106, head -8, 64 marked cells.")
    print("Canonical register state after 205 inline instructions.")
    print("Enumerator entry after 72604 transitions: state 106, head -8, 197 marked cells.")


if __name__ == "__main__":
    main()
