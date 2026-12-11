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

theorem Layout.frame_eq (layout : Layout) (pc : String) (p k : Nat) (rs ts : Registers)
    (v w : Nat → M)
    (gap : v layout.count + ((p - pc.length : Nat) : M) =
      w layout.count + ((k - pc.length : Nat) : M))
    (regs : ∀ i, i < layout.count →
      ∀ tail, wordAfter v (rs i) tail = wordAfter w (ts i) tail) :
    code (layout.frame pc p rs) v = code (layout.frame pc k ts) w := by
  have eqfile := file_eq rs ts v w regs layout.registers
    (fun _ member => layout.mem_registers member) 0
  simp only [Layout.frame, Layout.frameNames, Model.code, pose, ↓reduceIte, ← wordAfter_zero,
    wordAfter_append, wordAfter_marks, wordAfter, ← repeatBit_add]
  simp only [bitsOf, wordAfter_bits _ (· == '1') v w, String.length_toList, gap, eqfile,
    List.reduceReplicate, wordAfter, pushBit_false_zero]

theorem Layout.frame_cast (layout : Layout) (pc : String) (width : Nat) (rs : Registers)
    (v : Nat → Nat) :
    code (layout.frame pc width rs) (fun i => (v i : M)) =
      ((encodeLiteral ((layout.frame pc width rs).decode v) : Nat) : M) := by
  simp only [Layout.frame, Layout.frameNames, Model.code, pose, WordConfig.decode, facing,
    ↓reduceIte, word_cast, encodeLiteral, encode_cast]

theorem Layout.decode_eq (layout : Layout) {pc : String} {p k : Nat} {rs ts : Registers}
    {v w : Nat → Nat} (same : code (layout.frame pc p rs) v = code (layout.frame pc k ts) w) :
    (layout.frame pc p rs).decode v = (layout.frame pc k ts).decode w := by
  apply encodeLiteral_injective
  have left : code (layout.frame pc p rs) v = encodeLiteral ((layout.frame pc p rs).decode v) := by
    simpa only [Arithmetic.natCast_nat] using layout.frame_cast (M := Nat) pc p rs v
  have right : code (layout.frame pc k ts) w = encodeLiteral ((layout.frame pc k ts).decode w) := by
    simpa only [Arithmetic.natCast_nat] using layout.frame_cast (M := Nat) pc k ts w
  exact left.symm.trans (same.trans right)

theorem Layout.empty (layout : Layout) (pc : String) (width r : Nat) (hr : r < layout.count)
    (rs : Nat → M) (e : M) (zero : rs r = 0) :
    code (layout.frame pc width (Turing.Store.set «variables» r [])) (layout.values rs e) =
      code (layout.frame pc width «variables») (layout.values rs e) := by
  apply layout.frame_eq _ _ _ _ _ _ _ rfl
  intro i bound tail
  by_cases eq : i = r <;>
    simp [Turing.Store.set, «variables», wordAfter, Layout.values, eq, Nat.ne_of_lt hr, zero]

theorem Layout.marked (layout : Layout) (pc : String) (width r : Nat) (hr : r < layout.count)
    (rs ts : Nat → M) (e : M) (added : rs r + 1 = ts r)
    (other : ∀ i, i ≠ r → rs i = ts i) :
    code (layout.frame pc width (Turing.Store.set «variables» r [.bit true,.rep r])) (layout.values rs e) =
      code (layout.frame pc width «variables») (layout.values ts e) := by
  apply layout.frame_eq
  · simp [Layout.values]
  · intro i bound tail
    by_cases eq : i = r
    · subst i
      simp [Turing.Store.set, «variables», Layout.values, Nat.ne_of_lt hr, wordAfter, ← repeatBit_succ, added]
    · simp [Turing.Store.set, «variables», Layout.values, Nat.ne_of_lt bound, wordAfter, eq, other i eq]

theorem Layout.grow (layout : Layout) (pc : String) (width : Nat) (len : pc.length ≤ width)
    (rs : Nat → M) (e : M) :
    code (layout.frame pc (width+1) «variables») (layout.values rs e) =
      code (layout.frame pc width «variables») (layout.values rs (e+1)) := by
  apply layout.frame_eq
  · simp only [Layout.values, ↓reduceIte]
    rw [show width+1-pc.length = (width-pc.length)+1 from by omega, Nat.cast_succ]
    ac_rfl
  · intro i bound tail
    simp [«variables», wordAfter, Layout.values, Nat.ne_of_lt bound]

theorem Layout.increment (layout : Layout) (pc : String) (width : Nat) (len : pc.length ≤ width)
    (r : Nat) (hr : r < layout.count) (rs : Nat → M) (e : M) :
    code (layout.frame pc (width+1) (Turing.Store.set «variables» r [.bit true,.rep r])) (layout.values rs e) =
      code (layout.frame pc width «variables») (layout.values (Store.set rs r (rs r+1)) (e+1)) := by
  exact (layout.marked pc _ r hr rs _ e (by simp [Store.set])
    (fun i different => by simp [Store.set, different])).trans (layout.grow pc width len _ e)

theorem Layout.decrement_source (layout : Layout) (pc : String) (width r : Nat)
    (hr : r < layout.count) (rs : Nat → M) (e previous : M) (added : previous + 1 = rs r) :
    code (layout.frame pc width (Turing.Store.set «variables» r [.bit true,.rep r]))
        (layout.values (Store.set rs r previous) e) =
      code (layout.frame pc width «variables») (layout.values rs e) := by
  apply layout.marked pc width r hr _ rs e
  · simpa only [Store.set, ↓reduceIte] using added
  · intro i different
    simp [Store.set, different]

end Turing.RegisterMachine.DecoderFrame
