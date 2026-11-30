module
public import I0469.ArithmeticSchedule
public import I0469.ArithmeticMP
public import I0469.ArithmeticExtra
public import I0469.ArithmeticAXOutput
public import I0469.ArithmeticProofWords

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization (cantor cantorLeft cantorRight cantorLeft_pair cantorRight_pair
  modelSearchRegisters boundaryRegisters packModelCommand)
open I0451.Logic (Command ProofStore)
open I0451.Runtime (putRegister putRegister_read)
open NativeDispatch (Handler)
open ArithmeticProofWords (execute axioms)
open ArithmeticDerivation (modelTag)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def outcome (reserve : List V) (next queue : V) : Option (ProofStore V) → Prop
  | none => arithmeticHalting.val.Evalb (![] : Fin 0 → V)
  | some s => AtCommand reserve next queue s

private theorem registers_ext {r s : Fin 9 → V} (a : r 0 = s 0) (b : r 1 = s 1) (c : r 2 = s 2)
    (d : r 3 = s 3) (e : r 4 = s 4) (f : r 5 = s 5) (g : r 6 = s 6) (h : r 7 = s 7) (i : r 8 = s 8) : r = s := by
  funext j
  have positions : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem select_succ (fallback first : NativeControl.Site) (rest : List NativeControl.Site) (n : V) :
    selectSite fallback (first :: rest) (n + 1) = selectSite fallback rest n := by
  simp [selectSite, add_tsub_cancel_right]

private theorem select_nat (fallback : NativeControl.Site) (sites : List NativeControl.Site) (n : Nat) :
    selectSite fallback sites (n : V) = (sites[n]?).getD fallback := by
  induction n generalizing sites with
  | zero => cases sites <;> simp [selectSite]
  | succ n ih =>
    cases sites with
    | nil => rfl
    | cons a rest =>
      rw [Nat.cast_succ, select_succ]
      exact ih rest

private theorem ax_site (mode : V) : selectSite Handler.ax.site dispatchAlternatives (mode + 4) = Handler.ax.site := by
  have count : mode + 4 = mode + 1 + 1 + 1 + 1 := by
    have four : (4 : V) = 1 + 1 + 1 + 1 := by norm_num
    rw [four]
    simp [add_assoc]
  rw [count, dispatchAlternatives, select_succ, select_succ, select_succ, select_succ]
  rfl

private theorem zero_mode (n q : V) (s : ProofStore V) :
    putRegister (modelSearchRegisters n q s) 3 0 = modelSearchRegisters n q s :=
  putRegister_read _ _

private theorem small_mode (n : Nat) (below : n ≤ 4) : (n : V) - 4 = 0 :=
  sub_eq_zero_iff_le.mpr (by exact Nat.cast_le.mpr below)

/-- One packed command has precisely the literal physical effect used
by the internal compiler. The terminal outcome is the arithmetic halt. -/
theorem AtCommand.run_packet {reserve : List V} {next queue tail : V} {s : ProofStore V} (h : AtCommand reserve next queue s)
    (nonempty : reserve ≠ []) (cmd : Command V) (packed : packModelCommand cmd tail = commandPacket next queue) :
    outcome reserve (followingCandidate next queue) tail (execute cmd s) := by
  let index := followingCandidate next queue
  have decoded := h.decode nonempty
  dsimp only at decoded
  rw [← packed] at decoded
  cases cmd with
  | mp p =>
    let fields := modelSearchRegisters index tail {s with operand := s.operand + p}
    have selected : selectSite Handler.ax.site dispatchAlternatives (0 : V) = Handler.mp.site := by
      simpa [dispatchAlternatives] using select_nat (V := V) Handler.ax.site dispatchAlternatives 0
    have mode : (0 : V) - 4 = 0 := small_mode 0 (by decide)
    have input : AtRegisters (0 : V) reserve Handler.mp.site fields := by
      simpa only [packModelCommand, cantorLeft_pair, cantorRight_pair, selected, mode, zero_mode, index, fields]
        using decoded
    have ran := input.mp nonempty rfl rfl
    have cache : fields 5 = s.cache := rfl
    have probe : probeCode fields = modelTag 0 s.top (s.operand + p) := by
      have operand : fields 4 = s.operand + p := rfl
      have top : fields 1 = s.top := rfl
      rw [probeCode, operand, top, ArithmeticDerivation.modelTag, Nat.cast_zero, add_zero]
    by_cases accepted : s.cache = modelTag 0 s.top (s.operand + p)
    · simp only [execute, if_pos accepted, outcome]
      have result : mpRegisters fields = modelSearchRegisters index tail
          ⟨s.operand + p, cantor 0 s.stack, s.operand + p, 0⟩ := by
        rw [mpRegisters, if_pos (cache.trans (accepted.trans probe.symm))]
        apply registers_ext <;> simp [mpCleared, emittedRegisters, savedRegisters,
          fields, modelSearchRegisters, boundaryRegisters, putRegister]
      change AtRegisters (0 : V) reserve (Seed.site .fresh) (modelSearchRegisters index tail
        ⟨s.operand + p, cantor 0 s.stack, s.operand + p, 0⟩)
      exact result ▸ ran
    · simp only [execute, if_neg accepted, outcome]
      have result : mpRegisters fields = modelSearchRegisters index tail ⟨0, s.stack, s.operand + p, 0⟩ := by
        rw [mpRegisters, if_neg (fun hit => accepted (cache.symm.trans (hit.trans probe)))]
        apply registers_ext <;> simp [mpCleared, fields, modelSearchRegisters, boundaryRegisters, putRegister]
      change AtRegisters (0 : V) reserve (Seed.site .fresh) (modelSearchRegisters index tail
        ⟨0, s.stack, s.operand + p, 0⟩)
      exact result ▸ ran
  | drop p =>
    let fields := modelSearchRegisters index tail {s with operand := s.operand + p}
    have selected : selectSite Handler.ax.site dispatchAlternatives (1 : V) = Handler.drop.site := by
      simpa [dispatchAlternatives] using select_nat (V := V) Handler.ax.site dispatchAlternatives 1
    have mode : (1 : V) - 4 = 0 := by simpa only [Nat.cast_one] using small_mode (V := V) 1 (by decide)
    have input : AtRegisters (0 : V) reserve Handler.drop.site fields := by
      simpa only [packModelCommand, cantorLeft_pair, cantorRight_pair, selected, mode, zero_mode, index, fields]
        using decoded
    have result : emittedRegisters 5 fields = modelSearchRegisters index tail
        ⟨s.cache, cantor s.top s.stack, s.operand + p, s.cache⟩ := by
      apply registers_ext <;> simp [emittedRegisters, savedRegisters, fields, modelSearchRegisters, boundaryRegisters, putRegister]
    change AtRegisters (0 : V) reserve (Seed.site .fresh) (modelSearchRegisters index tail
      ⟨s.cache, cantor s.top s.stack, s.operand + p, s.cache⟩)
    exact result ▸ input.drop nonempty rfl rfl
  | nip p =>
    let fields := modelSearchRegisters index tail {s with operand := s.operand + p}
    have selected : selectSite Handler.ax.site dispatchAlternatives (2 : V) = Handler.nip.site := by
      simpa [dispatchAlternatives] using select_nat (V := V) Handler.ax.site dispatchAlternatives 2
    have mode : (2 : V) - 4 = 0 := small_mode 2 (by decide)
    have input : AtRegisters (0 : V) reserve Handler.nip.site fields := by
      simpa only [packModelCommand, cantorLeft_pair, cantorRight_pair, selected, mode, zero_mode, index, fields]
        using decoded
    have ran := input.nip nonempty rfl rfl
    have cache : fields 5 = s.cache := rfl
    rw [cache] at ran
    by_cases hit : s.cache = 1
    · simpa only [execute, if_pos hit, outcome] using ran
    · have result : nipRegisters fields = modelSearchRegisters index tail
          ⟨s.top, (I0451.Arithmetization.cantorDecode s.stack).2, s.operand + p,
            (I0451.Arithmetization.cantorDecode s.stack).1⟩ := by
        apply registers_ext <;> simp [nipRegisters, fields, modelSearchRegisters, boundaryRegisters, putRegister, cantorLeft, cantorRight]
      simpa only [execute, if_neg hit, outcome, result] using ran
  | extra p =>
    let fields := modelSearchRegisters index tail {s with operand := s.operand + p}
    have selected : selectSite Handler.ax.site dispatchAlternatives (3 : V) = Handler.extra.site := by
      simpa [dispatchAlternatives] using select_nat (V := V) Handler.ax.site dispatchAlternatives 3
    have mode : (3 : V) - 4 = 0 := small_mode 3 (by decide)
    have input : AtRegisters (0 : V) reserve Handler.extra.site fields := by
      simpa only [packModelCommand, cantorLeft_pair, cantorRight_pair, selected, mode, zero_mode, index, fields]
        using decoded
    have result : extraRegisters fields = modelSearchRegisters index tail
        ⟨(ExtraOutput.rankCode : V), cantor (ExtraOutput.choiceCode : V) (cantor s.top s.stack), 0, 0⟩ := by
      apply registers_ext <;> simp [extraRegisters, storeFormula, fields, modelSearchRegisters, boundaryRegisters, putRegister]
    change AtRegisters (0 : V) reserve (Seed.site .fresh) (modelSearchRegisters index tail
      ⟨(ExtraOutput.rankCode : V), cantor (ExtraOutput.choiceCode : V) (cantor s.top s.stack), 0, 0⟩)
    exact result ▸ input.extra nonempty rfl rfl rfl
  | ax mode p y f =>
    let fields := putRegister (modelSearchRegisters index (cantor y (cantor f tail)) {s with operand := s.operand + p}) 3 mode
    have input : AtRegisters (0 : V) reserve Handler.ax.site fields := by
      simpa only [packModelCommand, cantorLeft_pair, cantorRight_pair, ax_site, add_tsub_cancel_right, index, fields] using decoded
    have result : axRegisters fields = modelSearchRegisters index tail (axioms mode y f {s with operand := s.operand + p}) := by
      rw [axRegisters_eval fields rfl rfl]
      apply registers_ext <;> simp [axResult, axArguments, axClean, assembleRegisters, axioms,
        fields, modelSearchRegisters, boundaryRegisters, putRegister]
    change AtRegisters (0 : V) reserve (Seed.site .fresh) (modelSearchRegisters index tail
      (axioms mode y f {s with operand := s.operand + p}))
    exact result ▸ input.ax nonempty rfl rfl

end PalomarI0469.ArithmeticMachine
