module
public import Turing.RegisterMachine.Tape.DecoderFrame
public import Turing.Machine.Tape.ModelReplay
public import Turing.Machine.Tape.StandardReplay

open Turing.Encoding.Bits
@[expose] public section

namespace Turing.RegisterMachine.DecoderFrame

open Turing.Machine.Tape Turing.Machine.Tape.Model Turing.ArithmeticMachine
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem file_eq {count : Nat} (rs ts : Registers) (v w : Nat → M)
    (ok : ∀ i, i < count → ∀ tail, wordAfter v (rs i) tail = wordAfter w (ts i) tail)
    (is : List Nat) (bound : ∀ i ∈ is, i < count) (last : M) :
    wordAfter v (is.flatMap fun i => [.bit false,.bit true] ++ rs i) last =
    wordAfter w (is.flatMap fun i => [.bit false,.bit true] ++ ts i) last := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.flatMap_cons, wordAfter_append, wordAfter]
    rw [ih (fun j hj => bound j (List.mem_cons_of_mem _ hj)), ok i (bound i (List.mem_cons_self ..))]

theorem UnaryLayout.frame_eq (layout : UnaryLayout) (pc : List Bool) (p k : Nat) (rs ts : Registers)
    (v w : Nat → M)
    (gap : v layout.count + ((p - pc.length : Nat) : M) =
      w layout.count + ((k - pc.length : Nat) : M))
    (regs : ∀ i, i < layout.count →
      ∀ tail, wordAfter v (rs i) tail = wordAfter w (ts i) tail) :
    code (layout.frameAtLeast pc p rs) v = code (layout.frameAtLeast pc k ts) w := by
  have eqfile := file_eq rs ts v w regs layout.registers
    (fun _ member => layout.mem_registers member) 0
  simp only [UnaryLayout.frameAtLeast, UnaryLayout.schema, Schema.assemble, List.append_nil, List.nil_append, Model.code, pose, ↓reduceIte, ← wordAfter_zero,
    wordAfter_append, wordAfter_marks, wordAfter, ← repeatBit_add]
  have bits (xs : List Bool) (tail : M) :
      wordAfter v (xs.map Atom.bit) tail = wordAfter w (xs.map Atom.bit) tail :=
    wordAfter_bits xs id v w tail
  simp only [bits, gap, eqfile,
    List.reduceReplicate, wordAfter, pushBit_false_zero]

theorem UnaryLayout.frame_cast (layout : UnaryLayout) (pc : List Bool) (width : Nat) (rs : Registers)
    (v : Nat → Nat) :
    code (layout.frameAtLeast pc width rs) (fun i => (v i : M)) =
      ((encodeLiteral ((layout.frameAtLeast pc width rs).decode v) : Nat) : M) := by
  simp only [UnaryLayout.frameAtLeast, UnaryLayout.schema, Schema.assemble, List.append_nil, List.nil_append, Model.code, pose, WordConfig.decode, facing,
    ↓reduceIte, word_cast, encodeLiteral, encode_cast]

theorem UnaryLayout.decode_eq (layout : UnaryLayout) {pc : List Bool} {p k : Nat} {rs ts : Registers}
    {v w : Nat → Nat} (same : code (layout.frameAtLeast pc p rs) v = code (layout.frameAtLeast pc k ts) w) :
    (layout.frameAtLeast pc p rs).decode v = (layout.frameAtLeast pc k ts).decode w := by
  apply encodeLiteral_injective
  have left : code (layout.frameAtLeast pc p rs) v = encodeLiteral ((layout.frameAtLeast pc p rs).decode v) := by
    simpa only [Arithmetic.natCast_nat] using layout.frame_cast (M := Nat) pc p rs v
  have right : code (layout.frameAtLeast pc k ts) w = encodeLiteral ((layout.frameAtLeast pc k ts).decode w) := by
    simpa only [Arithmetic.natCast_nat] using layout.frame_cast (M := Nat) pc k ts w
  exact left.symm.trans (same.trans right)

theorem UnaryLayout.empty (layout : UnaryLayout) (pc : List Bool) (width r : Nat) (hr : r < layout.count)
    (rs : Nat → M) (e : M) (zero : rs r = 0) :
    code (layout.frameAtLeast pc width (Turing.Store.set «variables» r [])) (layout.values rs e) =
      code (layout.frameAtLeast pc width «variables») (layout.values rs e) := by
  apply layout.frame_eq _ _ _ _ _ _ _ rfl
  intro i bound tail
  by_cases eq : i = r <;>
    simp [Turing.Store.set, «variables», wordAfter, UnaryLayout.values, eq, Nat.ne_of_lt hr, zero]

theorem UnaryLayout.marked (layout : UnaryLayout) (pc : List Bool) (width r : Nat) (hr : r < layout.count)
    (rs ts : Nat → M) (e : M) (added : rs r + 1 = ts r)
    (other : ∀ i, i ≠ r → rs i = ts i) :
    code (layout.frameAtLeast pc width (Turing.Store.set «variables» r [.bit true,.rep r])) (layout.values rs e) =
      code (layout.frameAtLeast pc width «variables») (layout.values ts e) := by
  apply layout.frame_eq
  · simp [UnaryLayout.values]
  · intro i bound tail
    by_cases eq : i = r
    · subst i
      simp [Turing.Store.set, «variables», UnaryLayout.values, Nat.ne_of_lt hr, wordAfter, ← repeatBit_succ, added]
    · simp [Turing.Store.set, «variables», UnaryLayout.values, Nat.ne_of_lt bound, wordAfter, eq, other i eq]

theorem UnaryLayout.grow (layout : UnaryLayout) (pc : List Bool) (width : Nat) (len : pc.length ≤ width)
    (rs : Nat → M) (e : M) :
    code (layout.frameAtLeast pc (width+1) «variables») (layout.values rs e) =
      code (layout.frameAtLeast pc width «variables») (layout.values rs (e+1)) := by
  apply layout.frame_eq
  · simp only [UnaryLayout.values, ↓reduceIte]
    rw [show width+1-pc.length = (width-pc.length)+1 from by omega, Nat.cast_succ]
    ac_rfl
  · intro i bound tail
    simp [«variables», wordAfter, UnaryLayout.values, Nat.ne_of_lt bound]

theorem UnaryLayout.increment (layout : UnaryLayout) (pc : List Bool) (width : Nat) (len : pc.length ≤ width)
    (r : Nat) (hr : r < layout.count) (rs : Nat → M) (e : M) :
    code (layout.frameAtLeast pc (width+1) (Turing.Store.set «variables» r [.bit true,.rep r])) (layout.values rs e) =
      code (layout.frameAtLeast pc width «variables») (layout.values (Store.set rs r (rs r+1)) (e+1)) := by
  exact (layout.marked pc _ r hr rs _ e (by simp [Store.set])
    (fun i different => by simp [Store.set, different])).trans (layout.grow pc width len _ e)

theorem UnaryLayout.decrement_source (layout : UnaryLayout) (pc : List Bool) (width r : Nat)
    (hr : r < layout.count) (rs : Nat → M) (e previous : M) (added : previous + 1 = rs r) :
    code (layout.frameAtLeast pc width (Turing.Store.set «variables» r [.bit true,.rep r]))
        (layout.values (Store.set rs r previous) e) =
      code (layout.frameAtLeast pc width «variables») (layout.values rs e) := by
  apply layout.marked pc width r hr _ rs e
  · simpa only [Store.set, ↓reduceIte] using added
  · intro i different
    simp [Store.set, different]

end Turing.RegisterMachine.DecoderFrame
