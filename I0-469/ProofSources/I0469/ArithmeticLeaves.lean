module
public import I0469.ArithmeticFrames
public import I0469.ArithmeticPure
public import I0469.NativeControl

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization
open ArithmeticHalting (table)
open Runtime Decoder

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem path_of_decode {address suffix port : Nat} {word : List Bool}
    (decode : decodeInstruction 118 root address = some (word, port, suffix)) :
    Path canonicalDecoder canonicalRank root word port := by
  obtain ⟨read, rest, stop, tape, size, path⟩ := canonical_paths address
  have computed := decode_instruction_path path rest size
  rw [← tape] at computed
  have same := Option.some.inj (decode.symm.trans computed)
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, _⟩ := same
  exact path

private theorem add_headroom {gap : V} {word next : List Bool} {growth : Nat}
    (room : (131 : V) ≤ gap + (word.length : V)) (wide : word.length ≤ next.length + growth) :
    (131 : V) ≤ gap + (growth : V) + (next.length : V) := by
  have enough : (word.length : V) ≤ (growth : V) + (next.length : V) := by
    simpa only [Nat.cast_add] using (Nat.cast_le (α := V)).mpr (show word.length ≤ growth + next.length by omega)
  exact room.trans (by simpa only [add_assoc] using add_le_add_right enough gap)

private theorem selector_gap {gap : V} {word : List Bool} {port : Nat} (i : Fin 9)
    (path : Path canonicalDecoder canonicalRank root word port)
    (room : (131 : V) ≤ gap + (word.length : V)) :
    ∃ base : V, base + (i.val : V) + 1 + 1 + 1 + 1 = gap := by
  let needed := i.val + 1 + 1 + 1 + 1
  have small : needed + word.length ≤ 131 := by
    have count := i.isLt
    have length := canonical_word_length path
    dsimp [needed]
    omega
  have castSize : (needed : V) + (word.length : V) ≤ 131 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using (Nat.cast_le (α := V)).mpr small
  have fits : (needed : V) ≤ gap := le_of_add_le_add_right (castSize.trans room)
  exact ⟨gap - (needed : V), by
    simpa only [needed, Nat.cast_add, Nat.cast_one, add_assoc] using sub_add_self_of_le fits⟩

theorem ModelAt.increment {start n value : V} {a b : List Bool} {ns suffix : List V} {i : Fin 9}
    (h : ModelAt start a ((n :: ns) ++ value :: suffix)) (row : NativeControl.Increment a b i)
    (rank : suffix.length = i.val) (fits : b.length ≤ 131) :
    ModelAt start b ((n :: ns) ++ (value + 1) :: suffix) := by
  obtain ⟨gap, room, initial⟩ := h
  have path := path_of_decode row.1
  obtain ⟨base, width⟩ := selector_gap i path room
  have moves := increment_model i.isLt path base n value ns suffix rank
  rw [width] at moves
  have headroom : (131 : V) ≤ gap + ((addressCarry a.reverse).reverse.length : V) := by
    have length : a.length ≤ (addressCarry a.reverse).reverse.length := by
      simpa only [List.length_reverse] using addressCarry_length a.reverse
    exact room.trans (add_le_add_right (Nat.cast_le.mpr length) gap)
  have next : ModelAt start (addressCarry a.reverse).reverse ((n :: ns) ++ (value + 1) :: suffix) :=
    ⟨gap, headroom, initial.trans moves⟩
  exact next.relabel row.2 fits

theorem ModelAt.decrement_positive {start n value : V} {a b c : List Bool} {ns suffix : List V} {i : Fin 9}
    (h : ModelAt start a ((n :: ns) ++ (value + 1) :: suffix)) (row : NativeControl.Decrement a b c i)
    (rank : suffix.length = i.val) (fits : b.length ≤ 131) :
    ModelAt start b ((n :: ns) ++ value :: suffix) := by
  obtain ⟨gap, room, initial⟩ := h
  have path := path_of_decode row.1
  obtain ⟨base, width⟩ := selector_gap i path room
  have moves := decrement_model_positive i.isLt path base n value ns suffix rank
  rw [width] at moves
  have length : a.length ≤ (addressCarry a.reverse).reverse.length := by
    simpa only [List.length_reverse] using addressCarry_length a.reverse
  have headroom := add_headroom (growth := 1) room (length.trans (Nat.le_succ _))
  have next : ModelAt start (addressCarry a.reverse).reverse ((n :: ns) ++ value :: suffix) :=
    ⟨gap + 1, by simpa only [Nat.cast_one] using headroom, initial.trans moves⟩
  exact next.relabel row.2.1 fits

theorem ModelAt.decrement_zero {start last : V} {a b c rest : List Bool} {before suffix : List V}
    {i : Fin 9} {trailing : Nat} (h : ModelAt start a ((before ++ [last]) ++ 0 :: suffix))
    (row : NativeControl.Decrement a b c i) (rank : suffix.length = i.val) (fits : c.length ≤ 131)
    (split : a.reverse = List.replicate trailing true ++ false :: rest) :
    ModelAt start c ((before ++ [last]) ++ 0 :: suffix) := by
  obtain ⟨gap, room, initial⟩ := h
  have path := path_of_decode row.1
  obtain ⟨base, width⟩ := selector_gap i path room
  have moves := decrement_model_zero i.isLt path split base last before suffix rank
  dsimp only at moves
  have extra : base + (i.val : V) + (trailing : V) + 1 + 1 + 1 + 1 + 1 + 1 =
      gap + ((trailing + 2 : Nat) : V) := by
    rw [← width]
    simp only [Nat.cast_succ]
    ac_rfl
  rw [width, extra] at moves
  have skipped : stripMarked false a.reverse 1 = some rest := by
    rw [split]
    have finish : stripMarked false rest 0 = some rest := by cases rest <;> rfl
    exact (strip_first false trailing 0 rest).trans finish
  have target : tapeCode (addressCarry rest).reverse = tapeCode c := by
    simpa only [skipped, Option.map_some, Option.some.injEq] using row.2.2
  have enough : a.length ≤ (addressCarry rest).reverse.length + (trailing + 2) := by
    have length := congrArg List.length split
    simp only [List.length_reverse, List.length_append, List.length_replicate, List.length_cons] at length
    have carry := addressCarry_length rest
    rw [List.length_reverse]
    omega
  have next : ModelAt start (addressCarry rest).reverse ((before ++ [last]) ++ 0 :: suffix) :=
    ⟨gap + ((trailing + 2 : Nat) : V), add_headroom room enough, initial.trans moves⟩
  exact next.relabel target fits

theorem ModelAt.jump {start : V} {a b : List Bool} {port : Nat} {bank : List V}
    (h : ModelAt start a bank) (jump : NativeControl.Jump a b port) (fits : b.length ≤ 131) :
    ModelAt start b bank := by
  obtain ⟨gap, room, initial⟩ := h
  obtain ⟨decoded, pure, _, target⟩ := jump
  have path := path_of_decode decoded
  obtain ⟨next, growth, update, moves⟩ := pure_step_model path pure
    (modelRepeat false gap (modelBlocks bank 0))
  have same : tapeCode next = tapeCode b := by simpa only [update, Option.map_some, Option.some.injEq] using target
  have progress : ModelReaches table (modelFrame a gap bank) (modelFrame next (gap + (growth : V)) bank) := by
    simpa only [modelFrame, modelPack_append, ← modelRepeat_nat, ← modelRepeat_add] using moves
  have endpoint : ModelAt start next bank :=
    ⟨gap + (growth : V), add_headroom room (pure_headroom update), initial.trans progress⟩
  exact endpoint.relabel same fits

theorem ModelAt.halts {word : List Bool} {bank : List V}
    (h : ModelAt (0 : V) word bank)
    (decode : decodeInstruction 118 root (tapeCode word) = some (word, workingStates, 0)) :
    arithmeticHalting.val.Evalb (![] : Fin 0 → V) := by
  obtain ⟨gap, _, initial⟩ := h
  have finish := decode_right (path_of_decode decode) (by decide +kernel) (by decide +kernel)
    (modelRepeat false gap (modelBlocks bank 0))
  obtain ⟨time, ran⟩ := initial.trans finish
  exact halts_at ((trace_from_blank table time).symm.trans ran)

end PalomarI0469.ArithmeticMachine
