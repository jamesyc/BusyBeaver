module
public import I0469.NativeReader

@[expose] public section
namespace PalomarI0469.NativeDispatch
open NativeControl NativeReader PalomarI0469.Runtime

set_option maxRecDepth 10000

inductive Handler where
  | mp | drop | nip | extra | ax

def Handler.site : Handler → Site
  | .mp => bits "1111"
  | .drop => bits "1110101"
  | .nip => bits "1110100101"
  | .extra => bits "1110100100101"
  | .ax => bits "11101001001001"

def select : Nat → Handler
  | 0 => .mp
  | 1 => .drop
  | 2 => .nip
  | 3 => .extra
  | _ + 4 => .ax

private def alternatives : List Site :=
  [Handler.mp.site, Handler.drop.site, Handler.nip.site, Handler.extra.site]

private theorem dispatch_rows :
    Switch 3 (bits "11100") alternatives Handler.ax.site := by
  refine .branch (b := bits "11101000") (by decide +kernel) ?_
  refine .branch (b := bits "11101001000") (by decide +kernel) ?_
  refine .branch (b := bits "11101001001000") (by decide +kernel) ?_
  exact .branch (by decide +kernel) (.done _)

private theorem selected_site (n : Nat) :
    alternatives[n]?.getD Handler.ax.site = (select n).site := by
  rcases n with _ | _ | _ | _ | n <;> rfl

/-- Dispatch consumes the selector for the four named handlers and leaves
the residual axiom mode when the selector is at least four. -/
theorem run {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers) :
    Advances reserve Reader.operand.exit r (select (r 3)).site (write r 3 (r 3 - 4)) := by
  have address : tapeCode Reader.operand.exit = tapeCode (bits "11100") := by decide +kernel
  intro s input
  have result := dispatch_rows.run nonempty r s ⟨input.1.trans address, input.2⟩
  rw [selected_site] at result
  exact result

theorem return_dispatch (reserve : List Nat) (r : Registers) :
    Advances reserve (bits "111011") r (Seed.site .fresh) r :=
  (show Jump (bits "111011") (Seed.site .fresh) breakOne from by decide +kernel).run reserve r

theorem return_nip (reserve : List Nat) (r : Registers) :
    Advances reserve (bits "111010011") r (Seed.site .fresh) r :=
  (show Jump (bits "111010011") (bits "111011") breakOne from by decide +kernel).run reserve r |>.trans
    (return_dispatch reserve r)

theorem return_extra (reserve : List Nat) (r : Registers) :
    Advances reserve (bits "111010010011") r (Seed.site .fresh) r :=
  (show Jump (bits "111010010011") (bits "111010011") breakOne from by decide +kernel).run reserve r |>.trans
    (return_nip reserve r)

theorem return_ax (reserve : List Nat) (r : Registers) :
    Advances reserve (bits "111010010010011") r (Seed.site .fresh) r :=
  (show Jump (bits "111010010010011") (bits "111010010011") breakOne from by decide +kernel).run reserve r |>.trans
    (return_extra reserve r)

end PalomarI0469.NativeDispatch
