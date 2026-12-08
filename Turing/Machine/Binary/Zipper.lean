module
public import Turing.Machine.Binary

/-! Finite executable tapes for binary machines. Each side starts next to
the head. Missing squares read as false. The absolute position is retained
in the zipper and forgotten by the head-relative tape projection. -/

@[expose] public section

namespace Turing.Machine.Binary

structure Zipper (Q : Type) where
  state : Q
  position : Int
  left : List Bool
  head : Bool
  right : List Bool
  deriving DecidableEq

namespace Zipper

variable {Q : Type}

def project (z : Zipper Q) : Configuration Q :=
  ⟨z.state, ⟨z.head, Turing.ListBlank.mk z.left, Turing.ListBlank.mk z.right⟩⟩

def applyAction (z : Zipper Q) (a : Action Q) : Zipper Q :=
  match a.direction with
  | .left => ⟨a.next, z.position - 1, z.left.tail, z.left.headD false, a.write :: z.right⟩
  | .right => ⟨a.next, z.position + 1, a.write :: z.left, z.right.headD false, z.right.tail⟩

def step (δ : Transition Q) (z : Zipper Q) : Option (Zipper Q) :=
  (δ z.state z.head).map z.applyAction

theorem step_project (δ : Transition Q) (z : Zipper Q) :
    (step δ z).map project = Binary.step δ z.project := by
  rcases z with ⟨q, p, l, h, r⟩
  simp only [step, project, Binary.step]
  cases e : δ q h with
  | none => rfl
  | some a =>
    rcases a with ⟨w, d, q'⟩
    cases d <;> cases l <;> cases r <;> rfl

abbrev run (δ : Transition Q) (z : Zipper Q) :=
  Turing.PartialRun.advance (step δ) z

theorem run_project (δ : Transition Q) (z : Zipper Q) (n : Nat) :
    (run δ z n).map project = execute δ z.project n :=
  Turing.PartialRun.advance_map project (step_project δ) z n

def blank (start : Q) : Zipper Q := ⟨start, 0, [], false, []⟩

end Zipper
end Turing.Machine.Binary
