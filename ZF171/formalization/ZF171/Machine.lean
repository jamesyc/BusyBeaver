module

public import ZF171.Table

/-!
# The blank-tape computation of ZF171

The unique undefined table entry has state 120 and scanned bit zero.
The reachability theorem characterizes halting by a visit to this entry.
-/

@[expose] public section

namespace ZF171

def initial : Configuration (Fin 171) :=
  ⟨0, Turing.Tape.mk₁ []⟩

def run : Nat → Option (Configuration (Fin 171)) :=
  execute table initial

def Halts : Prop := ∃ n, run n = none

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- This finite assertion covers all 342 entries, including the other bit at state 120. -/
theorem halt_iff_control :
    ∀ (q : Fin 171) (b : Bool), table q b = none ↔ q = 120 ∧ b = false := by
  decide

/-- Having a halting arm is sufficient for halting precisely when it is reached. -/
theorem halts_iff_reaches :
    Halts ↔ ∃ (n : Nat) (c : Configuration (Fin 171)),
      run n = some c ∧ c.state = 120 ∧ c.tape.head = false := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨n, _, c, hc, hu⟩ := (execute_none_iff table initial k).mp hk
    exact ⟨n, c, hc, (halt_iff_control _ _).mp hu⟩
  · rintro ⟨n, c, hc, hq, hb⟩
    exact ⟨n + 1, (execute_none_iff table initial _).mpr
      ⟨n, Nat.lt_succ_self n, c, hc, (halt_iff_control _ _).mpr ⟨hq, hb⟩⟩⟩

end ZF171
