"""Synchronize Lean's literal table and replay with the I0-469 machine data."""

import argparse
from collections import deque
from functools import cache
from hashlib import sha256
from itertools import groupby, pairwise
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "ProofSources"
STATES = 469
CALIBRATION = 1_005_660
LOADER = 39_753
LOADER_CUT = 39_733
CANONICAL_LOADER = 39_769
CHUNK = 2_000
CHUNKS_PER_MODULE = 64
DIGEST = "5dc7e6c0cc4091f0f3d8b192ec56c883cd720a71351e535c734ecb03e897a9ff"
NAMED_DIGEST = "b41df6f1ba613e4b63ac60f4d2aa9b8fc368e9885f44066f4077548acab43aff"
PARENT_DIGEST = "5153b87d3d57d303bb6c2cf1bc106637812896d93a265d8bc798c5bd5fd358c2"
CANONICAL_DIGEST = "bafa99dae05956beaec8ac9dcb975b0c0f879d4d0bc75736411287a00299ecbe"
SEED_DIGEST = "e5bd663557e035bcd14c9c630bb059c3034e208bce42d8c26d3c64112d17a24d"


def checked_text(name, digest):
    data = (ROOT / "data" / name).read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Unexpected SHA-256 for {name}")
    return data.decode("ascii")


def named_rows(name, digest, *, totalize_increment=True):
    start, *lines = checked_text(name, digest).splitlines()
    if start != "#! start 0.boot.A":
        raise ValueError(f"Wrong start state in {name}")
    rows = {}
    for line in lines:
        state, read, write, direction, target = line.split()
        key = state, int(read)
        if key in rows or read not in ("0", "1") or write not in ("0", "1") or direction not in "LR":
            raise ValueError(f"Invalid named row: {line}")
        rows[key] = int(write), direction, target
    if totalize_increment and ("1.inc", 0) in rows and ("1.inc", 1) not in rows:
        rows["1.inc", 1] = (1, "R", "1.inc")
    return rows


def number_named(rows):
    names = {"0.boot.A": 0}
    queue = deque(names)
    while queue:
        state = queue.popleft()
        for read in range(2):
            _, _, target = rows[state, read]
            if target != "halt" and target not in names:
                names[target] = len(names)
                queue.append(target)
    if len(names) != STATES or len(rows) != 2 * STATES:
        raise ValueError("Wrong named table dimensions")
    names["halt"] = STATES
    return names


def literal_rows():
    name = "zfc-i0-direct-469.tm"
    start, *lines = checked_text(name, DIGEST).splitlines()
    if start != "#! start 0" or len(lines) != 2 * STATES:
        raise ValueError("Wrong literal table dimensions")
    rows = []
    for index, line in enumerate(lines):
        state, read, write, direction, target = line.split()
        if (int(state), int(read)) != divmod(index, 2):
            raise ValueError(f"Unexpected literal row: {line}")
        if write not in ("0", "1") or direction not in "LR" or not 0 <= int(target) <= STATES:
            raise ValueError(f"Invalid literal row: {line}")
        rows.append((int(write), direction, int(target)))
    if [(i, row) for i, row in enumerate(rows) if row[2] == STATES] != [(291, (1, "R", STATES))]:
        raise ValueError("Unexpected halt transition")
    named = named_rows("direct469-named.tm", NAMED_DIGEST)
    names = number_named(named)
    for (state, read), (write, direction, target) in named.items():
        if rows[2 * names[state] + read] != (write, direction, names[target]):
            raise ValueError(f"Named table mismatch at {state}/{read}")
    return rows, names


def companion_source(rows, names):
    reference = named_rows("direct470-s32-rehomed-named.tm", PARENT_DIGEST)
    restored = names | {"node_16.0": STATES + 1}
    if len(reference) != 2 * (STATES + 1):
        raise ValueError("Unexpected number of rows in the unmerged reference")
    patches = {}
    for (state, read), (write, direction, target) in reference.items():
        q = restored[state]
        row = write, direction, restored[target]
        if q > STATES or rows[2 * q + read] != row:
            patches[q, read] = row
    old = restored["node_16.0"]
    merged = names["node_1.0"]
    inlet = names["node_17.0"]
    if set(patches) != {(old, 0), (old, 1), (merged, 1), (inlet, 1)}:
        raise ValueError("Unexpected changes relative to the unmerged reference")

    def action(q, read):
        write, direction, target = patches[q, read]
        return f"some ({str(bool(write)).lower()}, {str(direction == 'R').lower()}, {target})"

    return f"""module
public import I0469.Literal

@[expose] public section
namespace PalomarI0469
open BinaryTape

/-- The rehomed, unmerged S32 reference in released numbering, with
the restored node_16.0 numbered {old}. -/
def unmerged (q : Nat) (b : Bool) : Option (Bool × Bool × Nat) :=
  if q = {old} then
    if b then {action(old, 1)} else {action(old, 0)}
  else if b then
    if q = {merged} then {action(merged, 1)}
    else if q = {inlet} then {action(inlet, 1)}
    else machine q b
  else machine q b

end PalomarI0469
"""


def packed_fields(values, width):
    return sum(value << (width * index) for index, value in enumerate(values))


def row_code(write, direction, target):
    return 4 * target + 2 * write + (direction == "R")


def decoder_frontiers(source, target, common, numbering):
    """Propose the finite comparison graph. Lean checks every proposed edge."""
    root = "main().0"

    def walk(table, state, head, word, width):
        for moves in range(6):
            if state in common or head == width:
                return state, head, word
            if moves == 5 or not 0 <= head < width:
                raise ValueError(f"Unresolved decoder window at {state}/{head}/{width}")
            bit = (word >> head) & 1
            write, direction, state = table[state, bit]
            word = (word & ~(1 << head)) | (write << head)
            head += 1 if direction == "R" else -1

    initial = root, root, 1, 1, 1
    ids = {initial: 0}
    todo = deque([initial])
    links = []
    while todo:
        a, b, source_left, target_left, width = todo.popleft()
        for bit in range(2):
            x = walk(source, a, width, source_left | (bit << width), width + 1)
            y = walk(target, b, width, target_left | (bit << width), width + 1)
            if x[0] in common or y[0] in common:
                if x != y or x[0] not in common:
                    raise ValueError(f"Decoder exits disagree at {(a, b, bit)}")
                links.append(1023)
                continue
            if width == 2:
                if (x[2] & 1) != (y[2] & 1):
                    raise ValueError("The two forgotten tape bits disagree")
                next_context = x[0], y[0], x[2] >> 1, y[2] >> 1, 2
            else:
                next_context = x[0], y[0], x[2], y[2], 2
            if next_context not in ids:
                ids[next_context] = len(ids)
                todo.append(next_context)
            links.append(ids[next_context])
    if len(ids) != 533 or links.count(1023) != 132:
        raise ValueError("Unexpected decoder comparison graph dimensions")
    values = [
        numbering[a] | numbering[b] << 9 | l << 18 | r << 20 | (width - 1) << 22
        for a, b, l, r, width in ids
    ]
    return values, links


def canonical_decoder_source(names):
    table = named_rows("direct469-canonical-named.tm", CANONICAL_DIGEST, totalize_increment=False)
    target = named_rows("direct470-s32-rehomed-named.tm", PARENT_DIGEST)
    states = {q for q, _ in table}
    numbering = names | {"node_16.0": STATES + 1}
    for q in sorted(states - numbering.keys()):
        numbering[q] = len(numbering)
    decoder = {q for q in states if not q[0].isdigit()}

    @cache
    def rank(q):
        if q not in decoder:
            return 0
        return 1 + max(rank(table[q, bit][2]) for bit in range(2))

    limit = len(numbering)
    if max(numbering.values()) >= 511 or max(map(rank, decoder)) != rank("main().0") or rank("main().0") != 118:
        raise ValueError("Unexpected canonical decoder dimensions")
    heights = [0] * limit
    rows = [0] * (2 * limit)
    for q in decoder:
        heights[numbering[q]] = rank(q)
    for (q, bit), (write, direction, target_state) in table.items():
        rows[2 * numbering[q] + bit] = row_code(write, direction, numbering[target_state]) + 1

    # Maximum trailing zero count on entry to each decoder control.
    prior = [0] * limit
    # Lower bounds on preceding ones (up to two) and zeros (up to one).
    marks = [(2, 1)] * limit
    marks[numbering["main().0"]] = (0, 0)
    for q in sorted(decoder, key=rank, reverse=True):
        for bit in range(2):
            count = 0 if bit else prior[numbering[q]] + 1
            destination = table[q, bit][2]
            if count > 7:
                raise ValueError("The canonical path can exit the return scanner early")
            if destination in decoder:
                j = numbering[destination]
                prior[j] = max(prior[j], count)
                ones, zeros = marks[numbering[q]]
                next_ones, next_zeros = marks[j]
                marks[j] = min(next_ones, ones + bit), min(next_zeros, zeros + (1 - bit))

    target_states = {q for q, _ in target}
    common = {q for q in states & target_states if q[0].isdigit() and not q.startswith("0.")}
    common.add("halt")
    contexts, links = decoder_frontiers(table, target, common, numbering)

    return f"""module
public import I0469.Literal
public import I0469.DecoderRouting

@[expose] public section
namespace PalomarI0469.Decoder
open BinaryTape

/-- Labels shared with the released machine keep its numbering. Absent
canonical labels use unused numbers. Codes reserve zero for missing rows. -/
def canonicalLimit : Nat := {limit}
def canonicalRanks : Nat := {packed_fields(heights, 7):#x}
def canonicalRows : Nat := {packed_fields(rows, 11):#x}
def canonicalPriorZeros : Nat := {packed_fields(prior, 3):#x}
def canonicalPrefixMarks : Nat := {packed_fields((ones | zeros << 2 for ones, zeros in marks), 3):#x}

def prefixMarks (q : Nat) (bit : Bool) : Nat :=
  let code := canonicalPrefixMarks >>> (3 * q)
  if bit then code &&& 3 else (code >>> 2) &&& 1

def priorZeros (q : Nat) : Nat := (canonicalPriorZeros >>> (3 * q)) &&& 7

def canonicalRank (q : Nat) : Nat :=
  if q < canonicalLimit then (canonicalRanks >>> (7 * q)) &&& 127 else 0

def canonicalMachine : TMN := fun q bit =>
  if q < canonicalLimit then
    match (canonicalRows >>> (11 * (2 * q + bit.toNat))) &&& 2047 with
    | 0 => none
    | code + 1 => some (code.testBit 1, code.testBit 0, code / 4)
  else none

/-- Numeric arithmetic ports selected by a read-preserving right exit. -/
def numericPorts : Nat := {sum(1 << numbering[q] for q in states if q.startswith("3.")):#x}
def numericPort (q : Nat) : Bool := numericPorts.testBit q

def canonicalDecoder : TMN := fun q bit =>
  if 0 < canonicalRank q then canonicalMachine q bit else none

/-- Recurrent runtime states shared by both tables, plus halt. -/
def commonPorts : Nat := {sum(1 << numbering[q] for q in common):#x}

def commonPort (q : Nat) : Bool := decide (q < canonicalLimit) && commonPorts.testBit q

def canonicalContinueTwo : Nat := {numbering["6.continue.2"]}
def incrementPort : Nat := {numbering["3.nextproof.inc"]}
def canonicalIncrementEntry : Nat := {numbering["1.inc"]}
def incrementScan : Nat := {numbering["1.inc.b"]}

def frontierCount : Nat := {len(contexts)}
def frontierCodes : Nat := {packed_fields(contexts, 23):#x}
def successorCodes : Nat := {packed_fields(links, 10):#x}

def frontier (i : Fin frontierCount) : Frontier :=
  let code := frontierCodes >>> (23 * i.val)
  let leftWindow (bits : Nat) :=
    if code.testBit 22 then [bits.testBit 1, bits.testBit 0] else [bits.testBit 0]
  ⟨⟨code &&& 511, leftWindow (code >>> 18)⟩,
   ⟨(code >>> 9) &&& 511, leftWindow (code >>> 20)⟩⟩

def successor (i : Fin frontierCount) (bit : Bool) : Nat :=
  (successorCodes >>> (10 * (2 * i.val + bit.toNat))) &&& 1023

end PalomarI0469.Decoder
"""


def literal_source(rows, names):
    packed = packed_fields((row_code(*row) for row in rows), 11)
    return f"""namespace PalomarI0469
open BinaryTape

/-- Consecutive 11-bit rows, each `4 * next + 2 * write + moveRight`. -/
def literal : Nat := {packed:#x}

def workingStates : Nat := {STATES}

def machine : TMN := fun q b =>
  if q < workingStates then
    let code := (literal >>> (11 * (2 * q + b.toNat))) &&& 2047
    some (code.testBit 1, code.testBit 0, code / 4)
  else none

def blank : Conf := zc 0 [] []
def root : Nat := {names["main().0"]}

end PalomarI0469
"""


def checkpoints(rows):
    """Record offsets with a sparse tape, independently of Lean's packed replay."""
    boundaries = sorted({0, LOADER_CUT, LOADER, CALIBRATION, *range(CHUNK, CALIBRATION, CHUNK)})
    state = head = 0
    ones = set()
    cursor = 0
    for end in boundaries:
        for _ in range(cursor, end):
            write, direction, state = rows[2 * state + (head in ones)]
            if state == STATES:
                raise ValueError("Unexpected halt during calibration")
            if write:
                ones.add(head)
            else:
                ones.discard(head)
            head += 1 if direction == "R" else -1
        left = sum(1 << (head - cell - 1) for cell in ones if cell < head)
        right = sum(1 << (cell - head) for cell in ones if cell >= head)
        yield end, state, left, right
        cursor = end


def replay_module(imports, declarations, options=""):
    lines = ["module", *(f"public import {name}" for name in imports), "",
             "@[expose] public section", "namespace PalomarI0469", ""]
    if options:
        lines.extend([options, ""])
    return "\n".join([*lines, *declarations, "", "end PalomarI0469", ""])


def joined_trace(name, steps, start, end, pieces):
    def join(pieces):
        if len(pieces) == 1:
            return pieces[0]
        middle = len(pieces) // 2
        return f"(join {join(pieces[:middle])} {join(pieces[middle:])})"

    return (
        f"theorem {name} : packedRun machine {steps} {start} = some {end} := by\n"
        f"  have trace := {join(pieces)}\n"
        "  exact trace"
    )


def calibrated_frame_source(point, loader):
    _, _, left, tape = point
    canonical = named_rows("direct469-canonical-named.tm", CANONICAL_DIGEST, totalize_increment=False)
    state = "main().0"
    word = []
    while not state[0].isdigit() and state != "halt":
        bit = (tape >> len(word)) & 1
        word.append(bit)
        state = canonical[state, bit][2]
    if left != 1 or state != "3.nextproof.decnz":
        raise ValueError("Unexpected calibrated marker or issue port")
    span = next(i for i in range(len(word), tape.bit_length()) if (tape >> i) & 1)
    def bank_code(tape, offset):
        bits = "".join(str((tape >> i) & 1) for i in range(offset, tape.bit_length()))
        blocks = bits.split("0")
        if any(not block for block in blocks):
            raise ValueError("The register bank contains an extra separator")
        chunks = []
        for value, run in groupby(len(block) - 1 for block in blocks):
            length = len(list(run))
            chunks.append(f"[{value}]" if length == 1 else f"List.replicate {length} {value}")
        return " ++ ".join(chunks)

    _, _, marker, cold = loader
    if marker != 1:
        raise ValueError("Unexpected loader marker")
    loader_gap = (cold & -cold).bit_length() - 1
    code = ", ".join("true" if bit else "false" for bit in word)
    return replay_module(["I0469.Bootstrap.Checkpoints"], [
        f"def calibratedWord : List Bool := [{code}]",
        f"def calibratedGap : Nat := {span - len(word)}",
        f"def calibratedBank : List Nat := {bank_code(tape, span)}",
        f"def initialGap : Nat := {loader_gap}",
        f"def initialBank : List Nat := {bank_code(cold, loader_gap)}",
    ])


def bootstrap_sources(rows, names):
    points = list(checkpoints(rows))
    offsets = [offset for offset, *_ in points]
    cut = offsets.index(LOADER_CUT)
    loader = offsets.index(LOADER)
    last = len(points) - 1
    if any(points[i][1] != names["main().0"] for i in (loader, last)):
        raise ValueError("Expected interpreter root at both replay endpoints")

    boundaries = [0, *range(loader, last, CHUNKS_PER_MODULE), last]
    labels = {0: "start", cut: "loaderCut", loader: "loaderExit", last: "calibrationExit"}
    names = {i: labels.get(i, f"boundary{n}") for n, i in enumerate(boundaries)}
    names[cut] = labels[cut]

    def tape_words(i):
        _, state, left, right = points[i]
        return f"({state}, {left:#x}, {right:#x})"

    boundary_data = replay_module(["I0469.ReplayChain"], [
        "/-- Boundary tape words, with the cell nearest the head in the least significant bit. -/",
        *(f"def {names[i]} : Packed := {tape_words(i)}" for i in boundaries),
    ])

    proofs = {
        "Bootstrap/Checkpoints.lean": boundary_data,
        "Bootstrap/CalibrationFrameData.lean": calibrated_frame_source(points[last], points[loader]),
    }
    modules = []
    segments = []
    for num, (start, end) in enumerate(pairwise(boundaries), 1):
        modules.append(f"I0469.Bootstrap.Segment{num}")
        segments.append(f"startupSegment{num}")
        first = start == 0
        replay_end = cut if first else end
        run_machine = "loaderPrefix" if first else "machine"
        run_name = "sharedLoaderPrefix" if first else segments[-1]
        data = ",\n".join(
            f"  ({offsets[i] - offsets[i - 1]}, {tape_words(i)})"
            for i in range(start + 1, replay_end + 1)
        )
        segment = f"""private def checkpoints : List Checkpoint := [
{data}
]

theorem {run_name} : packedRun {run_machine} {offsets[replay_end] - offsets[start]} {names[start]} =
    some {names[replay_end]} := by
  have checked : ReplayChain {run_machine} {names[start]} checkpoints := by
    unfold checkpoints
    repeat first
      | apply ReplayChain.next
      | exact ReplayChain.done _
      | as_aux_lemma => decide +kernel
  have result := checked.run
  exact result"""
        imports = ["I0469.Bootstrap.Checkpoints"]
        if first:
            imports.append("I0469.BootLoader")
            segment = f"def loaderCut : Packed := {tape_words(cut)}\n\n" + segment
            segment += f"""

theorem startupSegment1 : packedRun machine {LOADER} start = some loaderExit := by
  have run := join (loader_prefix_literal sharedLoaderPrefix)
    (show packedRun machine {LOADER - LOADER_CUT} loaderCut = some loaderExit by decide +kernel)
  exact run

theorem unmerged_loader : packedRun unmerged {LOADER} start = some loaderExit := by
  have run := join (loader_prefix_unmerged sharedLoaderPrefix)
    (show packedRun unmerged {LOADER - LOADER_CUT} loaderCut = some loaderExit by decide +kernel)
  exact run

theorem canonical_loader : packedRun Decoder.canonicalMachine {CANONICAL_LOADER} start = some loaderExit := by
  have run := join (loader_prefix_canonical sharedLoaderPrefix)
    (show packedRun Decoder.canonicalMachine {CANONICAL_LOADER - LOADER_CUT} loaderCut =
      some loaderExit by decide +kernel)
  exact run
"""
        proofs[f"Bootstrap/Segment{num}.lean"] = replay_module(
            imports, [segment],
            "set_option maxRecDepth 10000\nset_option maxHeartbeats 64000000",
        )
    proofs["Bootstrap.lean"] = replay_module(modules, [
        joined_trace("packed_loader_exact", LOADER, names[0], names[loader], segments[:1]),
        "",
        joined_trace("packed_calibration_exact", CALIBRATION, names[0], names[last], segments),
    ])
    return proofs


def independence_statement():
    shared = ROOT.parent / "I0-451/ProofSources/I0451"
    named_proofs = (shared / "Logic/NamedProofs.lean").read_text()
    syntax = named_proofs[named_proofs.index("inductive NamedFormula"):named_proofs.index("namespace NamedFormula")]
    close = (shared / "Logic/CloseNamed.lean").read_text()
    labels = close[close.index("noncomputable def freeLabels"):close.index("@[simp] theorem freeLabels_all")]
    models = "\n".join(
        "namespace I0451.Standalone" + (shared / f"Standalone/{name}.lean").read_text().split(
            "namespace I0451.Standalone", 1
        )[1]
        for name in ("ArithmeticSyntax", "SetModel")
    )
    marker = "namespace PalomarI0469.Standalone"
    claim = marker + (LEAN / "I0469/StandaloneStatement.lean").read_text().split(marker, 1)[1]
    for name in ("i0Axiom", "haltingArithmetic"):
        start = claim.index(":=", claim.index(f"def {name} ")) + 2
        end = claim.index("\n\n", start)
        claim = claim[:start] + " by sorry" + claim[end:]
    return (
        "\n/-! The fixed expressions for I₀ and halting are supplied by the solution. -/\n"
        "namespace I0451.Logic\n" + syntax + "namespace NamedFormula\n" + labels
        + "end NamedFormula\nend I0451.Logic\n\n" + models + "\n" + claim + "\n"
        + marker + "\n\ntheorem exactClaim : ExactClaim := by\n  sorry\n\nend PalomarI0469.Standalone\n"
    )


def challenge_source(literal, companion, checkpoints):
    shared = ROOT.parent / "ZF192/Support/ZF192Support/Machine/BinaryTape.lean"
    tape = shared.read_text().split("namespace BinaryTape", 1)[1].split("/-! ## Trimming", 1)[0]
    replay = (LEAN / "I0469/Replay.lean").read_text()
    packing = (LEAN / "I0469/TapeEncoding.lean").read_text()
    coding = replay.split("abbrev Packed", 1)[1].split("def packedStep", 1)[0]
    coding += "def tapeCode" + packing.split("def tapeCode", 1)[1].split("@[simp]", 1)[0]
    endpoints = "\n".join(
        line
        for line in checkpoints.splitlines()
        if line.startswith(("def loaderExit", "def calibrationExit"))
    )
    statement = (LEAN / "I0469/Statement.lean").read_text().split("namespace PalomarI0469", 1)[1]
    reference = companion.split("namespace PalomarI0469", 1)[1]
    return (
        "module\npublic import Std\n@[expose] public section\n\n"
        "/-! Standalone statements for the exact 469-state machine, its blank-tape startup, "
        "its equivalence with the unmerged reference, and its independence target. "
        "Generated by scripts/source.py. -/\n\n"
        "namespace BinaryTape" + tape + "end BinaryTape\n\n"
        + literal + "\nnamespace PalomarI0469" + reference
        + "\nnamespace PalomarI0469\nopen BinaryTape\n\n"
        + "abbrev Packed" + coding + endpoints + "\n\nend PalomarI0469\n\n"
        + "namespace PalomarI0469" + statement.removesuffix("end PalomarI0469\n")
        + "theorem loaderReplay : LoaderClaim := by\n  sorry\n\n"
        + "/-- On blank tape the released machine halts exactly when its unmerged reference halts. -/\n"
        + "theorem halts_iff_unmerged : Halts machine blank ↔ Halts unmerged blank := by\n"
        + "  sorry\n\nend PalomarI0469\n"
        + independence_statement()
    )


def sync(path, content, check):
    if check:
        if path.read_text() != content:
            raise ValueError(f"Regenerate {path.relative_to(ROOT)}")
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    checked_text("phase-proof.json", SEED_DIGEST)
    rows, names = literal_rows()
    literal = literal_source(rows, names)
    sync(LEAN / "I0469/Literal.lean", "module\npublic import ZF192Support.Machine.BinaryTape\n"
         "@[expose] public section\n\n" + literal, args.check)
    sync(LEAN / "I0469/CanonicalDecoderData.lean", canonical_decoder_source(names), args.check)
    companion = companion_source(rows, names)
    sync(LEAN / "I0469/Reference.lean", companion, args.check)
    bootstrap = bootstrap_sources(rows, names)
    for name, content in bootstrap.items():
        sync(LEAN / "I0469" / name, content, args.check)
    challenge = challenge_source(literal, companion, bootstrap["Bootstrap/Checkpoints.lean"])
    sync(LEAN / "Challenge.lean", challenge, args.check)
    print("Verified the exact 938-row I0-469 literal and replay data" if args.check else
          "Generated the I0-469 literal and replay")


if __name__ == "__main__":
    main()
