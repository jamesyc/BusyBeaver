module
public import Turing.Theory.I3.Model
public import Turing.Theory.I3.ZF
public import Turing.Theory.I3.ZFC
public import Turing.SetTheory.Membership.ZFC

open Turing.Logic.Membership
@[expose] public section

open Turing.Theory.I3

/-! Model consequences for the explicitly selected ZF and ZFC extensions. -/
namespace Turing.Theory.I3

open Turing.Logic.FirstOrder Turing.Logic.Membership

variable {V : Type u} {E : V → V → Prop}

theorem ZFCI3Model.zfc (h : ZFCI3Model E) : ZFCModel E :=
  (Theory.assignmentValid_adjoin_iff _ _ E).mp h |>.1

theorem ZFCI3Model.toZFI3 (h : ZFCI3Model E) : ZFI3Model E :=
  (Theory.assignmentValid_adjoin_iff _ _ E).mpr
    ⟨h.zfc.zf, ((Theory.assignmentValid_adjoin_iff _ _ E).mp h).2⟩

theorem ZFCI3Model.has_i3 (h : ZFCI3Model E) (env : Nat → V) : Internal.HasI3 E :=
  UncheckedSetFormula.holds_i3.mp (((Theory.assignmentValid_adjoin_iff _ _ E).mp h).2 env)

end Turing.Theory.I3
