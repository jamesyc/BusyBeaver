# Direct ZFC+I0: 469 physical states

The binary instance, working-state count, and digest are in README.md.
The axioms, formula IDs, proof-word grammar, legitimate NIP halt and
independence assumptions are those in base470/DIRECT_I0_PROOF.md,
base470/PAPER_PROOF.md, base470/REFINEMENT.md, and base470/COMPARE-470.md.
Finite runs do not establish consistency or global nonhalting.

## Independent source-order ingredient
Recompile the R23 source with only Schedule16 bit 32. In the actual
nonempty branch of the triangular pair helper, it increments its output
and drains the remaining first argument into the second, then continues.
The alternate does the drain before the increment. Live pair calls have
distinct registers: Scratch2 output, TopWFF and Scratch1 inputs. The
drain never tests the output and no outside branch enters either
interior, so both orders terminate and give the same result on every
natural input. Formula codes and the stack representation are unchanged.
Fixed factoring, rotation, physical routing, parity, INC strobe,
signed counter hoist and the exact common q85/q263 guard matching are
replayed. This S32 reference links at 470 without importing the old R12
two-packet merge; it already pays aux_node_30_0_node_108_0 and retains
node16.

## Whole fresh-command scratch invariant
A fresh command entry is normalized logical PC 000, not a physical
main root used for selector progress or an internal loop. The true
boot last nine unary runs are singletons, hence all nine registers
start zero. Assume both scratches clear at a fresh entry. A positive
PL header debit changes neither. The empty-header producer restores
both to zero (below). Each subsequent installed READ unpairs the old
packed word into the two clear scratches and transfers each output
destructively to its separate authorized register; even preexisting
additive Param1 is handled exactly. Both scratches therefore start
clear at each real handler.

PUSH first moves the old WFF floor to Scratch1, then pairs TopWFF
and Scratch1 into Scratch2 consuming both inputs, then drains
Scratch2 into the floor. CONS first unpairs the floor, drains
Scratch2 to restore the older tail, pairs TopWFF/Scratch1 into
now-clear Scratch2, and scales into TopWFF by draining Scratch2.
Literal writers and the compositions for equality, membership,
implication, quantification, negation, and conjunction therefore
leave both slots clear. A parameter emitter PUSHes, copies its
parameter to TopWFF and Scratch1, and restores the parameter by
draining Scratch1; Scratch2 remains zero. POP and the two AX reads
use the same destructive inverse-and-transfer law.

* MP's probe assembly preserves the invariant; it then drains
  TopWFF into Scratch1 and destructively compares Scratch1 with
  cache. The two compared counters clear in all order cases,
  and its optional commit is the same clean parameter emitter.
  Scratch2 is untouched by the check.
* DROP is that clean parameter-2 emitter.
* NIP sets Scratch1 to one and destructively checks cache. A hit
  legitimately halts and has no next boundary. A miss clears the
  compared counters and POP restores both scratches.
* EXTRA clears the designated two parameter fields, then executes
  only the fixed compositions of the clean constructors; EV loads
  and drains parameter slots and leaves no scratch obligation.
* AX uses the same clean emitters, constructors and old readers
  including its inline raw split. Its last copy drains Param3 into
  both distinct scratches. The first destructive freshness check
  clears Scratch1 and Param2, with only an optional TopWFF clear.
  Scratch2→Scratch1 then drains Scratch2; Param1→Param2 and the
  final destructive guard clear Scratch1/Param2, without affecting
  Scratch2. Both slots are therefore clear on every return.

This reasoning is over arbitrary natural operands, including malformed
raw proof numbers, not just well-formed formulas. Unused alternative
GEN, SELECT and WBI routines are not emitted. The independent zero/positive
CFG certificate in src/abstract_scratch.py also overapproximates both
signs of all other registers and confirms both scratch registers zero
at each genuine fresh command entry.

## Closed source rehome and exact binary merger
The only changed logical instructions are 010101 and 01101: node1/read1
credits the temporary and node5/read1 spends it. The source checker
covers 42,251 normalized PCs and 54,257 signed edges; it proves the
region has no external internal entry besides the genuine fresh guard,
and the paired exits from this region land at the same reader 10000.
Other independent reader ingresses are not treated as part of the claim.
The empty PL case copies n=NextProof to ProofList and credits the temporary
exactly n times while setting NextProof to zero. In the already proved
post-hoist chronology it increments NextProof once before each temporary
DECNZ, including the final zero test. Hence at the relevant exit
PL=n, NextProof=n+1, both scratches zero, and all other registers
unchanged. Rehome both trusted sites from Scratch1 to Scratch2. No
other guard can observe the transient slot.

Node1/read0 and node16/read0 already both do ProofList INC. Node1's
old sole inlet wrote 0 and moved R, whereas node16's only inlet wrote 1
and moved R. Both read1 cases see an intact current 1. From the
preserved current 1 move L into the paid S32 auxiliary. With previous0
it preserves 0, moves R to node30, and node30/read1 enters the new
authorized Scratch2 INC at the original head and tape. With previous1
it preserves 1 and moves R to node108, whose read1 is exactly the old
node16 erase-current-and-left CONTINUE. Rewire node16's one true inlet
to node1 and delete both of node16's rows. Nothing else changes. The
donor never reads arbitrary exterior; it uses only the adjacent authored
bit and the preserved current true 1. No new state, format, tag, or cold
initializer is used.

## Executable gates
The new reference need not match the old intermediate scratch values.
With the new reference fixed: 30,247 numeric first, 176,998 full selector
progress and 12,004 pure windows match exact state, head and tape, without
exceptional early rebounds. All 1,750 absolute virgin root checkpoints
match the rehomed pre-merge control. True calibration completes at
1,005,660 moves, depth118/min margin4. The 1M literal loop, genuine
NIP positive and malformed negative, 58 nested, 9 additive carry,
25 arbitrary raw cases including 3 authorized halts, 6 AX/EXTRA ingresses,
4 deeper EXTRA, and 60 independent old-field first-dispatch controls
pass. The paired wrong rehome test fails at a real native dispatcher,
and is retained separately under rejected.
