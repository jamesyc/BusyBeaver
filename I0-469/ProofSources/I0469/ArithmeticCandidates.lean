module
public import I0469.ArithmeticCommandStep
public import I0469.ArithmeticPackets

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization
open I0451.Logic (Command ProofStore)
open ArithmeticProofWords (storeCode storeDecode storeDecode_code execute)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem command_tail_le (cmd : Command V) (tail : V) : tail ≤ packModelCommand cmd tail := by
  have nested (a b : V) : b ≤ cantor a b := by simpa only [cantorRight_pair] using cantorRight_le (cantor a b)
  cases cmd with
  | mp p | drop p | nip p | extra p =>
    exact (nested p tail).trans (nested _ _)
  | ax mode p y f => exact (nested f tail).trans ((nested y _).trans ((nested p _).trans (nested _ _)))

theorem AtCommand.advance {reserve : List V} {next queue : V} {s : ProofStore V}
    (h : AtCommand reserve next queue s) (nonempty : reserve ≠ [])
    (never : ¬ arithmeticHalting.val.Evalb (![] : Fin 0 → V)) :
    ∃ tail s', tail ≤ commandPacket next queue ∧ AtCommand reserve (followingCandidate next queue) tail s' := by
  obtain ⟨cmd, tail, packed⟩ := packModelCommand_surjective (commandPacket next queue)
  have run := h.run_packet nonempty cmd packed
  cases executed : execute cmd s with
  | none => exact (never (by simpa only [executed, outcome] using run)).elim
  | some s' =>
    exact ⟨tail, s', packed ▸ command_tail_le cmd tail, by simpa only [executed, outcome] using run⟩

theorem command_definable (reserve : List V) :
    𝚺ᴬ₁-Relation₃[V] (fun next queue code => AtCommand reserve next queue (storeDecode code)) := by
  let regs (code : V) := modelSearchRegisters (π₁ code) (π₁ (π₂ code)) (storeDecode (π₂ (π₂ code)))
  have graphs (i : Fin 9) : 𝚺ᴬ₁-Function₁[V] (fun code => regs code i) := by
    have slots : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
    rcases slots with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp [regs, modelSearchRegisters, boundaryRegisters, storeDecode] <;> definability
  have field := at_registers_definable (start := (0 : V)) (reserve := reserve) (site := Seed.site .fresh) regs graphs
  have input : 𝚺ᴬ₁.DefinableFunction (V := V) (fun v : Fin 3 → V => ⟪v 0, v 1, v 2⟫) := by definability
  simpa only [regs, pi₁_pair, pi₂_pair] using Bounding.HierarchySymbol.DefinablePred.comp field input

/-- An invariant and a command boundary can advance together. -/
def CommandProgress (reserve : List V) (I : ProofStore V → Prop) : Prop :=
  ∀ {next queue : V} {s : ProofStore V}, AtCommand reserve next queue s → I s →
    ∃ tail s', tail ≤ commandPacket next queue ∧
      AtCommand reserve (followingCandidate next queue) tail s' ∧ I s'

theorem preserves_of_execute {reserve : List V} (nonempty : reserve ≠ [])
    {I : ProofStore V → Prop}
    (exec : ∀ cmd s, I s → ∃ t, execute cmd s = some t ∧ I t) : CommandProgress reserve I := by
  intro next queue s atCommand known
  obtain ⟨cmd, tail, packed⟩ := packModelCommand_surjective (commandPacket next queue)
  obtain ⟨t, step, carried⟩ := exec cmd s known
  have ran := atCommand.run_packet nonempty cmd packed
  exact ⟨tail, t, packed ▸ command_tail_le cmd tail, by simpa only [step, outcome] using ran, carried⟩

def BoundedCommandWith (I : ProofStore V → Prop) (reserve : List V) (next bound : V) : Prop :=
  ∃ queue code : V, queue ≤ bound ∧ AtCommand reserve next queue (storeDecode code) ∧ I (storeDecode code)

abbrev BoundedCommand (reserve : List V) (next bound : V) : Prop :=
  BoundedCommandWith (fun _ => True) reserve next bound

namespace BoundedCommandWith

variable {I : ProofStore V → Prop}

private theorem family_defined (defI : 𝚺ᴬ₁-Predicate[V] (fun code => I (storeDecode code)))
    (reserve : List V) (next bound : V → V) (dn : 𝚺ᴬ₁-Function₁[V] next) (db : 𝚺ᴬ₁-Function₁[V] bound) :
    𝚺ᴬ₁-Predicate[V] (fun j => BoundedCommandWith I reserve (next j) (bound j)) := by
  letI := db
  have bounded : 𝚺ᴬ₁.Definable (V := V) (fun v : Fin 3 → V => v 1 ≤ bound (v 2)) := by
    definability
  have legal : 𝚺ᴬ₁.Definable (V := V)
      (fun v : Fin 3 → V => AtCommand reserve (next (v 2)) (v 1) (storeDecode (v 0))) :=
    Bounding.HierarchySymbol.DefinableRel₃.comp (command_definable reserve)
      (dn.retraction ![2]) (by definability) (by definability)
  have carried := defI.retraction (![0] : Fin 1 → Fin 3)
  exact Bounding.HierarchySymbol.Definable.exsCons
    (Bounding.HierarchySymbol.Definable.exsCons (bounded.and (legal.and carried)))

theorem of_reached {reserve : List V} {next queue bound : V} {s : ProofStore V}
    (h : AtCommand reserve next queue s) (fits : queue ≤ bound) (carried : I s) :
    BoundedCommandWith I reserve next bound :=
  ⟨queue, storeCode s, fits, by simpa only [storeDecode_code] using And.intro h carried⟩

theorem fresh {reserve : List V} {next : V} (h : BoundedCommandWith I reserve next 0) :
    ∃ s, AtCommand reserve next 0 s ∧ I s := by
  obtain ⟨queue, code, bound, boundary, carried⟩ := h
  have empty : queue = 0 := le_antisymm bound (by simp)
  exact ⟨storeDecode code, empty ▸ boundary, carried⟩

/-- The pending queue decreases until it is empty, while the invariant
is carried through each command reached in the arithmetic model. -/
private theorem drain {reserve : List V} {next bound : V} (h : BoundedCommandWith I reserve next bound)
    (progress : CommandProgress reserve I) (defI : 𝚺ᴬ₁-Predicate[V] (fun code => I (storeDecode code))) :
    BoundedCommandWith I reserve next 0 := by
  have each : ∀ j ≤ bound, BoundedCommandWith I reserve next (bound - j) := by
    intro j
    induction j using ISigma1.sigma1_succ_induction with
    | zero => simpa only [Arithmetic.sub_zero] using fun _ : (0 : V) ≤ bound => h
    | succ j ih =>
      intro fits
      have before := succ_le_iff_lt.mp fits
      obtain ⟨queue, code, pending, old, carried⟩ := ih (le_of_lt before)
      by_cases empty : queue = 0
      · exact ⟨queue, code, by simp [empty], old, carried⟩
      · obtain ⟨tail, state, shorter, ran, valid⟩ := progress old carried
        rw [commandPacket, if_neg empty] at shorter
        rw [followingCandidate, if_neg empty] at ran
        exact of_reached ran (by
          simpa only [Arithmetic.sub_sub] using shorter.trans (tsub_le_tsub_right pending 1)) valid
    | hP =>
      have graph := family_defined defI reserve (fun _ => next) (fun j => bound - j) (by definability) (by definability)
      definability
  simpa only [Arithmetic.sub_self] using each bound (le_refl _)

private theorem following {reserve : List V} {next : V} (h : BoundedCommandWith I reserve next 0)
    (progress : CommandProgress reserve I) (defI : 𝚺ᴬ₁-Predicate[V] (fun code => I (storeDecode code))) :
    BoundedCommandWith I reserve (next + 1) 0 := by
  obtain ⟨s, first, carried⟩ := h.fresh
  obtain ⟨tail, s', _, after, valid⟩ := progress first carried
  simp only [followingCandidate, if_pos rfl] at after
  exact (of_reached after (le_refl tail) valid).drain progress defI

theorem visits {reserve : List V} {first candidate : V} (h : BoundedCommandWith I reserve first 0)
    (later : first ≤ candidate) (progress : CommandProgress reserve I)
    (defI : 𝚺ᴬ₁-Predicate[V] (fun code => I (storeDecode code))) :
    BoundedCommandWith I reserve candidate 0 := by
  have all : ∀ j : V, BoundedCommandWith I reserve (first + j) 0 := by
    intro j
    induction j using ISigma1.sigma1_succ_induction with
    | zero => simpa only [add_zero] using h
    | succ j ih => simpa only [add_assoc] using ih.following progress defI
    | hP => exact family_defined defI reserve (fun j => first + j) (fun _ => 0) (by definability) (by definability)
  exact (add_tsub_self_of_le later) ▸ all (candidate - first)

end BoundedCommandWith

theorem AtCommand.bounded {reserve : List V} {next queue bound : V} {s : ProofStore V}
    (h : AtCommand reserve next queue s) (fits : queue ≤ bound) : BoundedCommand reserve next bound :=
  BoundedCommandWith.of_reached h fits trivial

theorem BoundedCommand.fresh {reserve : List V} {next : V} (h : BoundedCommand reserve next 0) :
    ∃ s, AtCommand reserve next 0 s := by
  obtain ⟨s, reached, _⟩ := BoundedCommandWith.fresh h
  exact ⟨s, reached⟩

theorem BoundedCommand.visits {reserve : List V} {first candidate : V} (h : BoundedCommand reserve first 0)
    (later : first ≤ candidate) (nonempty : reserve ≠ [])
    (never : ¬ arithmeticHalting.val.Evalb (![] : Fin 0 → V)) :
    BoundedCommand reserve candidate 0 := by
  apply BoundedCommandWith.visits h later ?_ (by definability)
  intro next queue s reached _
  obtain ⟨tail, after, bound, ran⟩ := reached.advance nonempty never
  exact ⟨tail, after, bound, ran, trivial⟩

end PalomarI0469.ArithmeticMachine
