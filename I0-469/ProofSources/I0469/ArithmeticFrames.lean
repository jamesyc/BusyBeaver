module
public import I0469.ArithmeticBoundary
public import I0451.ArithmeticModelRun

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization
open ArithmeticHalting (table)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem pack_bits (word : List Bool) (tail : Nat) :
    I0451.pack word tail = word.foldr pushBit tail := by
  induction word with
  | nil => rfl
  | cons bit rest ih =>
    rw [I0451.pack_cons, List.foldr_cons, ih]
    simp [I0451.push, pushBit, add_comm]

private theorem frame_eq (word : List Bool) (gap : V) (bank : List V) :
    modelFrame word gap bank = I0451.Arithmetization.modelFrame word gap bank := by
  unfold modelFrame I0451.Arithmetization.modelFrame
  rfl

attribute [local irreducible] modelFrame trace ArithmeticHalting.table

/-- Trailing zero bits belong either to the address or to the gap. The
whole encoded tape depends on their combined width. -/
theorem model_frame_same {a b : List Bool} {gapA gapB : V}
    (same : tapeCode a = tapeCode b) (width : gapA + (a.length : V) = gapB + (b.length : V))
    (bank : List V) : modelFrame a gapA bank = modelFrame b gapB bank := by
  simp only [frame_eq]
  apply I0451.Arithmetization.modelFrame_equal _ width
  simpa only [pack_bits, tapeCode] using same

/-- Reachability at an instruction address includes the span invariant
needed by all subsequent selector and dispatch passes. -/
def ModelAt (start : V) (word : List Bool) (bank : List V) : Prop :=
  ∃ gap : V, (131 : V) ≤ gap + (word.length : V) ∧ ModelReaches table start (modelFrame word gap bank)

theorem ModelAt.relabel {start : V} {word next : List Bool} {bank : List V}
    (h : ModelAt start word bank) (same : tapeCode word = tapeCode next) (fits : next.length ≤ 131) :
    ModelAt start next bank := by
  obtain ⟨gap, room, ran⟩ := h
  let span := gap + (word.length : V)
  have width : (next.length : V) ≤ span := (Nat.cast_le.mpr fits).trans room
  have padded : span - (next.length : V) + (next.length : V) = span := sub_add_self_of_le width
  exact ⟨span - (next.length : V), padded.symm ▸ room,
    (model_frame_same same padded.symm bank) ▸ ran⟩

theorem model_at_definable {start : V} {word : List Bool} (bank : List (V → V))
    (defined : ∀ f ∈ bank, 𝚺ᴬ₁-Function₁[V] f) :
    𝚺ᴬ₁-Predicate[V] (fun n => ModelAt start word (bank.map (fun f => f n))) := by
  let fields := bank.map (fun f => fun v : Fin 2 → V => f (v 1))
  have graphs (g : (Fin 2 → V) → V) (member : g ∈ fields) : 𝚺ᴬ₁.DefinableFunction (V := V) g := by
    obtain ⟨f, found, rfl⟩ := List.mem_map.mp member
    letI := defined f found
    have projection : 𝚺ᴬ₁.DefinableFunction (V := V) (fun v : Fin 2 → V => v 1) := by definability
    exact Bounding.HierarchySymbol.DefinableFunction₁.comp (F := f) projection
  have frame : 𝚺ᴬ₁.DefinableFunction (V := V)
      (fun v : Fin 2 → V => modelFrame word (v 0) (bank.map (fun f => f (v 1)))) := by
    simpa only [frame_eq, fields, List.map_map, Function.comp_def] using
      modelFrame_family_definable word (fun v : Fin 2 → V => v 0) fields (by definability) graphs
  have traced : 𝚺ᴬ₁-Function₂[V] (trace table) := (trace_defined (V := V) table).to_definable
  let frameAt (v : Fin 3 → V) := modelFrame word (v 1) (bank.map (fun f => f (v 2)))
  let traceAt (v : Fin 3 → V) := trace table (v 0) start
  have frameDef : 𝚺ᴬ₁.DefinableFunction frameAt := by
    simpa [frameAt] using frame.retraction (![1, 2] : Fin 2 → Fin 3)
  have traceDef : 𝚺ᴬ₁.DefinableFunction traceAt := by
    simpa [traceAt, Matrix.comp_vecCons', Function.comp_def] using
      traced.retractiont (![ #0, &start] : Fin 2 → ArithmeticSemiterm V 3)
  have eqDef : 𝚺ᴬ₁.Definable (V := V) (fun v : Fin 2 → V => v 0 = v 1) := by definability
  have pair : ∀ i, 𝚺ᴬ₁.DefinableFunction ((![traceAt, frameAt] : Fin 2 → (Fin 3 → V) → V) i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact traceDef
    | succ i =>
      have only : i = 0 := Subsingleton.elim _ _
      subst i
      exact frameDef
  have read : 𝚺ᴬ₁.Definable (V := V) (fun v => traceAt v = frameAt v) := by
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using
      Bounding.HierarchySymbol.Definable.substitution (f := ![traceAt, frameAt]) eqDef pair
  have room : 𝚺ᴬ₁.Definable (V := V) (fun v : Fin 3 → V => (131 : V) ≤ v 1 + (word.length : V)) := by
    definability
  apply ((room.and read).exsCons.exsCons).of_iff
  intro v
  simp only [ModelAt, ModelReaches, traceAt, frameAt, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  exact ⟨fun ⟨gap, available, time, ran⟩ => ⟨gap, time, available, ran⟩,
    fun ⟨gap, time, available, ran⟩ => ⟨gap, available, time, ran⟩⟩

/-- Repeat a checked register loop for any internally finite count. Each
iteration can use a different arithmetic-model tape length and clock. -/
theorem ModelAt.repeat_at {start limit : V} {word : List Bool} {bank : List (V → V)}
    (defined : ∀ f ∈ bank, 𝚺ᴬ₁-Function₁[V] f)
    (first : ModelAt start word (bank.map (fun f => f 0)))
    (move : ∀ i < limit, ModelAt start word (bank.map (fun f => f i)) →
      ModelAt start word (bank.map (fun f => f (i + 1)))) :
    ∀ n ≤ limit, ModelAt start word (bank.map (fun f => f n)) := by
  intro n
  induction n using ISigma1.sigma1_succ_induction with
  | zero => exact fun _ => first
  | succ i ih =>
    intro bounded
    have before := succ_le_iff_lt.mp bounded
    exact move i before (ih (le_of_lt before))
  | hP =>
    have definable := model_at_definable (start := start) (word := word) bank defined
    definability

theorem model_boundary_at : ModelAt (0 : V) [] (freshBoundary.bank.map fun n : Nat => (n : V)) := by
  obtain ⟨time, gap, room, reached⟩ := model_fresh_boundary (V := V)
  exact ⟨gap, by simpa using room, time, (trace_from_blank table time).trans reached⟩

end PalomarI0469.ArithmeticMachine
