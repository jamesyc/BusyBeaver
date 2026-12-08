module
public import Turing.Theory.ZF.Source.Syntax
public import Turing.Logic.Membership.Renaming
@[expose] public section
namespace Turing.SetTheory.Representation
export Turing.Theory.ZF (Context ContextSub Row shiftContext ND)

namespace Row
export Turing.Theory.ZF.Row (seq branches)
end Row

namespace ND
export Turing.Theory.ZF.ND (ctx pc ii ie exp ci ce1 ce2 di1 di2 branchPair de wk allI allE exI exE)
end ND

def renameContext (σ : Nat → Nat) (Γ : Context) := Γ.map (rename σ)
def renameRow (σ : Nat → Nat) : Row → Row
 | .seq Γ a => .seq (renameContext σ Γ) (rename σ a)
 | .branches Γ a b c => .branches (renameContext σ Γ) (rename σ a) (rename σ b) (rename σ c)

theorem renameContext_shift (σ : Nat → Nat) (Γ : Context) :
 renameContext (lift σ) (shiftContext Γ) = shiftContext (renameContext σ Γ) := by
 simp only [renameContext, shiftContext, List.map_map]
 apply List.map_congr_left
 intro a _; exact rename_shift σ a

theorem contextSub_rename (σ : Nat → Nat) {Γ Δ : Context} (h : ContextSub Γ Δ) :
 ContextSub (renameContext σ Γ) (renameContext σ Δ) := by
 intro a ha
 obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
 exact List.mem_map.mpr ⟨b, h b hb, rfl⟩

theorem _root_.Turing.Logic.Membership.ND.weaken_cons {Γ : Context} {p q : Formula} (h : ND (.seq Γ p)) :
    ND (.seq (q::Γ) p) := ND.wk (fun _ ha => List.mem_cons_of_mem _ ha) h

theorem nd_truth (Γ : Context) : ND (.seq Γ (.imp .bot .bot)) :=
  ND.ii (ND.ctx (by simp))

end Turing.SetTheory.Representation
