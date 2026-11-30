module
public import I0469.NativeResolver

@[expose] public section
namespace PalomarI0469.NativeEmit
open NativeControl NativeStack PalomarI0469.Runtime

set_option maxRecDepth 10000

inductive Emitter where
  | drop | probe | commit

def Emitter.stem : Emitter → Site
  | .drop => bits "1110101"
  | .probe => bits "111100"
  | .commit => bits "1111111"

def Emitter.entry (e : Emitter) : Site := atSite e.stem "000"

def Emitter.exit : Emitter → Site
  | .drop => bits "111011"
  | .probe => bits "111101000"
  | .commit => bits "000"

def Emitter.param : Emitter → Fin 9
  | .drop => 5
  | .probe | .commit => 4

private theorem emit_rows (e : Emitter) : Emit e.entry e.exit e.param := by
  apply NativeResolver.emit_sound
  cases e <;> decide +kernel

theorem Emitter.run (e : Emitter) {reserve : List Nat} (nonempty : reserve ≠ [])
    (r : Registers) (first : r 6 = 0) (second : r 7 = 0) :
    Advances reserve e.entry r e.exit (emitted e.param r) :=
  (emit_rows e).run (by cases e <;> decide) (by cases e <;> decide) (by cases e <;> decide)
    nonempty r first second

end PalomarI0469.NativeEmit
