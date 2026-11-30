module
public import I0469.ArithmeticSeed
public import I0469.ArithmeticUnpair
public import I0469.NativeDispatch

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Runtime (putRegister putRegister_read putRegister_overwrite)
open NativeControl (Site bits)
open NativeReader (Reader)
open NativeDispatch (Handler)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def selectSite (fallback : Site) : List Site → V → Site
  | [], _ => fallback
  | first :: rest, n => if n = 0 then first else selectSite fallback rest (n - 1)

private theorem switch_entry_fits {i : Fin 9} {a fallback : Site} {exits : List Site}
    (rows : NativeControl.Switch i a exits fallback) (fits : fallback.length ≤ 131) : a.length ≤ 131 := by
  cases rows with
  | done => exact fits
  | branch first _ => exact decoded_site_fits first.1

theorem AtRegisters.switch {start : V} {reserve : List V} {r : Fin 9 → V} {a fallback : Site}
    {i : Fin 9} {exits : List Site} (h : AtRegisters start reserve a r)
    (rows : NativeControl.Switch i a exits fallback) (nonempty : reserve ≠ [])
    (fallbackFits : fallback.length ≤ 131) (exitsFit : ∀ exit ∈ exits, exit.length ≤ 131) :
    AtRegisters start reserve (selectSite fallback exits (r i)) (putRegister r i (r i - (exits.length : V))) := by
  revert exitsFit
  induction rows generalizing r with
  | done =>
    intro _
    simpa only [selectSite, List.length_nil, Nat.cast_zero, Arithmetic.sub_zero, putRegister_read] using h
  | @branch entry out selected fallback rest test more ih =>
    intro fits
    by_cases zero : r i = 0
    · have move := h.decrement_zero test nonempty (fits selected List.mem_cons_self) zero
      have debit : r i - ((selected :: rest).length : V) = r i := by rw [zero]; simp
      rw [debit, putRegister_read]
      simpa only [selectSite, zero, ite_true] using move
    · obtain ⟨value, positive⟩ := eq_succ_of_pos (pos_iff_ne_zero.mpr zero)
      let spent := putRegister r i value
      have move : AtRegisters start reserve out spent :=
        h.decrement_positive test nonempty (switch_entry_fits more fallbackFits) positive
      have finishes := ih move fallbackFits (fun exit member => fits exit (List.mem_cons_of_mem _ member))
      have target : (value + 1) - ((rest.length + 1 : Nat) : V) = value - (rest.length : V) := by
        rw [Nat.cast_succ, add_comm (rest.length : V), ← Arithmetic.sub_sub, Arithmetic.add_sub_self]
      simpa [selectSite, zero, positive, spent, putRegister_overwrite, target, List.length_cons] using finishes

def dispatchAlternatives : List Site := [Handler.mp.site, Handler.drop.site, Handler.nip.site, Handler.extra.site]

private theorem dispatch_rows : NativeControl.Switch 3 (bits "11100") dispatchAlternatives Handler.ax.site := by
  refine .branch (b := bits "11101000") (by decide +kernel) ?_
  refine .branch (b := bits "11101001000") (by decide +kernel) ?_
  refine .branch (b := bits "11101001001000") (by decide +kernel) ?_
  exact .branch (by decide +kernel) (.done _)

theorem AtRegisters.dispatch {start : V} {reserve : List V} {r : Fin 9 → V}
    (h : AtRegisters start reserve Reader.operand.exit r) (nonempty : reserve ≠ []) :
    AtRegisters start reserve (selectSite Handler.ax.site dispatchAlternatives (r 3)) (putRegister r 3 (r 3 - 4)) := by
  have control : AtRegisters start reserve (bits "11100") r :=
    ModelAt.relabel h (by decide +kernel) (by decide +kernel)
  have fits : ∀ b ∈ dispatchAlternatives, b.length ≤ 131 := by decide +kernel
  have run := control.switch dispatch_rows nonempty (by decide +kernel) fits
  simpa only [show dispatchAlternatives.length = 4 by decide, Nat.cast_ofNat] using run

/-- The literal command entry performs the rehomed seed, both input
reads, and dispatch in every model of the arithmetic base. -/
theorem AtRegisters.command_entry {start : V} {reserve : List V} {r : Fin 9 → V}
    (h : AtRegisters start reserve (Seed.site .fresh) r) (nonempty : reserve ≠ [])
    (scratch6 : r 6 = 0) (scratch7 : r 7 = 0) :
    let fields := readRegisters .operand (readRegisters .selector (seedRegisters r))
    AtRegisters start reserve (selectSite Handler.ax.site dispatchAlternatives (fields 3))
      (putRegister fields 3 (fields 3 - 4)) := by
  have seeded := h.seed nonempty scratch7
  have entry : AtRegisters start reserve Reader.selector.entry (seedRegisters r) :=
    ModelAt.relabel seeded (by decide +kernel) (by decide +kernel)
  have clear6 : seedRegisters r 6 = 0 := by unfold seedRegisters; split <;> simp [putRegister, scratch6]
  have clear7 : seedRegisters r 7 = 0 := by unfold seedRegisters; split <;> simp [putRegister, scratch7]
  exact (entry.read_both nonempty clear6 clear7).dispatch nonempty

theorem AtRegisters.return_dispatch {start : V} {reserve : List V} {r : Fin 9 → V}
    (h : AtRegisters start reserve (bits "111011") r) : AtRegisters start reserve (Seed.site .fresh) r :=
  h.jump (port := PalomarI0469.Runtime.breakOne) (by decide +kernel) (by decide)

theorem AtRegisters.return_nip {start : V} {reserve : List V} {r : Fin 9 → V}
    (h : AtRegisters start reserve (bits "111010011") r) : AtRegisters start reserve (Seed.site .fresh) r := by
  have next : AtRegisters start reserve (bits "111011") r :=
    h.jump (port := PalomarI0469.Runtime.breakOne) (by decide +kernel) (by decide)
  exact next.return_dispatch

theorem AtRegisters.return_extra {start : V} {reserve : List V} {r : Fin 9 → V}
    (h : AtRegisters start reserve (bits "111010010011") r) : AtRegisters start reserve (Seed.site .fresh) r := by
  have next : AtRegisters start reserve (bits "111010011") r :=
    h.jump (port := PalomarI0469.Runtime.breakOne) (by decide +kernel) (by decide)
  exact next.return_nip

theorem AtRegisters.return_ax {start : V} {reserve : List V} {r : Fin 9 → V}
    (h : AtRegisters start reserve (bits "111010010010011") r) : AtRegisters start reserve (Seed.site .fresh) r := by
  have next : AtRegisters start reserve (bits "111010010011") r :=
    h.jump (port := PalomarI0469.Runtime.breakOne) (by decide +kernel) (by decide)
  exact next.return_extra

end PalomarI0469.ArithmeticMachine
