module
public import Turing.Logic.Membership.Deduction

/-! The implicational argument for second incompleteness. The carrier may
be a type of closed sentences. Identification of the box with an actual
proof predicate belongs to the instance. -/
@[expose] public section

namespace Turing.Logic

structure ImplicationalDeduction (F : Type u) where
  proves : F → Prop
  falsum : F
  imp : F → F → F
  apply_imp {p q} : proves (imp p q) → proves p → proves q
  compose {p q r} : proves (imp p q) → proves (imp q r) → proves (imp p r)
  apply_under {p q r} : proves (imp p (imp q r)) → proves (imp p q) → proves (imp p r)

structure DerivabilityData {F : Type u} (D : ImplicationalDeduction F) where
  box : F → F
  necessitate {p} : D.proves p → D.proves (box p)
  distribute (p q) : D.proves (D.imp (box (D.imp p q)) (D.imp (box p) (box q)))
  iterate (p) : D.proves (D.imp (box p) (box (box p)))
  diagonal : ∃ g, D.proves (D.imp g (D.imp (box g) D.falsum)) ∧
    D.proves (D.imp (D.imp (box g) D.falsum) g)

theorem DerivabilityData.no_proof_of_internal_consistency {F : Type u} {D : ImplicationalDeduction F}
    (B : DerivabilityData D) (consistent : ¬D.proves D.falsum) :
    ¬D.proves (D.imp (B.box D.falsum) D.falsum) := by
  intro hcon
  obtain ⟨g, hg, back⟩ := B.diagonal
  have first := D.apply_imp (B.distribute _ _) (B.necessitate hg)
  have second := D.compose first (B.distribute (B.box g) D.falsum)
  have noG := D.compose (D.apply_under second (B.iterate g)) hcon
  exact consistent (D.apply_imp noG (B.necessitate (D.apply_imp back noG)))

namespace Membership.Theory

def deduction (T : Theory) : ImplicationalDeduction Formula where
  proves := T.Derives
  falsum := .bot
  imp := .imp
  apply_imp := Derives.app
  compose := fun a b => a.close_pair b fun _ h j =>
    ND.ii (ND.ie (ND.wk (fun _ => List.mem_cons_of_mem _) j)
      (ND.ie (ND.wk (fun _ => List.mem_cons_of_mem _) h) (ND.ctx List.mem_cons_self)))
  apply_under := fun a b => a.close_pair b fun _ h j =>
    ND.ii (ND.ie (ND.ie (ND.wk (fun _ => List.mem_cons_of_mem _) h) (ND.ctx List.mem_cons_self))
      (ND.ie (ND.wk (fun _ => List.mem_cons_of_mem _) j) (ND.ctx List.mem_cons_self)))

/-- An instance whose box and diagonal witness must preserve sentence closure. -/
def closedDeduction (T : Theory) : ImplicationalDeduction {p : Formula // Closed p} where
  proves p := T.Derives p.val
  falsum := ⟨.bot, trivial⟩
  imp p q := ⟨.imp p.val q.val, p.property, q.property⟩
  apply_imp := T.deduction.apply_imp
  compose := T.deduction.compose
  apply_under := T.deduction.apply_under

end Membership.Theory
end Turing.Logic
