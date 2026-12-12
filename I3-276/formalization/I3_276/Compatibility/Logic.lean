module
public import I3_276.Compatibility.Statement
public import Turing.Theory.I3.ZF
public import Turing.Theory.I3.ZFC

@[expose] public section

open Turing.Theory.I3

namespace I3_276.Compatibility

/-! Transfer between the frozen statement's syntax and the shared proof calculus. -/

namespace toShared

open PalomarI3380.Logic (Formula)

def formula : Formula → Turing.Logic.Membership.Formula
  | .bot => .bot
  | .mem i j => .mem i j
  | .eq i j => .eq i j
  | .and p q => .and (formula p) (formula q)
  | .or p q => .or (formula p) (formula q)
  | .imp p q => .imp (formula p) (formula q)
  | .all p => .all (formula p)
  | .ex p => .ex (formula p)

@[simp] theorem rename (σ : Nat → Nat) (p : Formula) :
    formula (PalomarI3380.Logic.rename σ p) = Turing.Logic.Membership.rename σ (formula p) := by
  induction p generalizing σ <;>
    simp_all only [formula, PalomarI3380.Logic.rename, Turing.Logic.Membership.rename]
  all_goals
    have same : PalomarI3380.Logic.lift σ = Turing.Logic.Membership.lift σ := by
      funext i
      cases i <;> rfl
    rw [same]

@[simp] theorem shift (p : Formula) :
    formula (PalomarI3380.Logic.shift p) = Turing.Logic.Membership.shift (formula p) :=
  rename Nat.succ p

@[simp] theorem subst (t : Nat) (p : Formula) :
    formula (PalomarI3380.Logic.subst t p) = Turing.Logic.Membership.subst t (formula p) :=
  rename (PalomarI3380.Logic.substMap t) p

@[simp] theorem bound (p : Formula) (n : Nat) :
    Turing.Logic.Membership.Bound (formula p) n ↔ PalomarI3380.Logic.Bound p n := by
  induction p generalizing n <;> simp_all only [formula, PalomarI3380.Logic.Bound, Turing.Logic.Membership.Bound]

@[simp] theorem eval {V : Type} (E : V → V → Prop) (p : Formula) (env : Nat → V) :
    Turing.Logic.Membership.eval E (formula p) env ↔ PalomarI3380.Logic.eval E p env := by
  induction p generalizing env <;> simp_all only [formula, PalomarI3380.Logic.eval, Turing.Logic.Membership.eval]
  all_goals rfl

@[simp] theorem shiftContext (Γ : PalomarI3380.Logic.Context) :
    (PalomarI3380.Logic.shiftContext Γ).map formula = Turing.Logic.Membership.shiftContext (Γ.map formula) := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih =>
    simpa only [PalomarI3380.Logic.shiftContext, Turing.Logic.Membership.shiftContext, List.map_cons, shift, List.cons.injEq, true_and]
      using ih

def row : PalomarI3380.Logic.Row → Turing.Logic.Membership.Row
  | .seq Γ p => .seq (Γ.map formula) (formula p)
  | .branches Γ p q r => .branches (Γ.map formula) (formula p) (formula q) (formula r)

theorem derivation {r : PalomarI3380.Logic.Row} (h : PalomarI3380.Logic.ND r) : Turing.Logic.Membership.ND (row r) := by
  induction h with
  | ctx h => exact .ctx (List.mem_map_of_mem h)
  | pc => exact .pc _ _ _
  | ii _ ih => exact .ii ih
  | ie _ _ ih ih' => exact .ie ih ih'
  | «exp» _ ih => exact .exp ih
  | ci _ _ ih ih' => exact .ci ih ih'
  | ce1 _ ih => exact .ce1 ih
  | ce2 _ ih => exact .ce2 ih
  | di1 _ ih => exact .di1 ih
  | di2 _ ih => exact .di2 ih
  | branchPair _ _ ih ih' => exact .branchPair ih ih'
  | de _ _ ih ih' => exact .de ih ih'
  | wk subset _ ih =>
    exact .wk (fun _ hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map_of_mem (subset _ hp)) ih
  | allI _ ih => exact .allI (by simpa only [row, shiftContext] using ih)
  | allE t _ ih => simpa only [row, subst] using Turing.Logic.Membership.ND.allE t ih
  | exI t _ ih => exact .exI t (by simpa only [row, subst] using ih)
  | exE _ _ ih ih' =>
    exact .exE ih (by simpa only [row, List.map_cons, shiftContext, shift] using ih')

@[simp] theorem allPrefix (n : Nat) (p : Formula) :
    formula (PalomarI3380.Logic.allPrefix n p) = Turing.Logic.Membership.allPrefix n (formula p) := by
  induction n <;> simp_all only [formula, PalomarI3380.Logic.allPrefix, Turing.Logic.Membership.allPrefix]

theorem zfAxiom {p : Formula} (h : PalomarI3380.Logic.Axiom p) : Turing.Theory.ZF.Axiom (formula p) := by
  rcases h with fixed | ⟨n, body, h, rfl⟩ | ⟨n, body, h, rfl⟩
  · apply Or.inl
    unfold PalomarI3380.Logic.FixedAxiom at fixed
    unfold Turing.Theory.ZF.FixedAxiom
    rcases fixed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      repeat' first | rfl | (left; rfl) | right
  · exact Or.inr (Or.inl ⟨n, formula body, (bound body _).mpr h, by
      simp only [PalomarI3380.Logic.separationSchema, Turing.SetTheory.Axioms.separationSchema, allPrefix,
        PalomarI3380.Logic.separationFormula, Turing.SetTheory.Axioms.separationFormula, PalomarI3380.Logic.sourceIff,
        Turing.Logic.Membership.sourceIff, formula, rename]
      rfl⟩)
  · exact Or.inr (Or.inr ⟨n, formula body, (bound body _).mpr h, by
      simp only [PalomarI3380.Logic.replacementSchema, Turing.SetTheory.Axioms.replacementSchema, allPrefix,
        PalomarI3380.Logic.replacementFormula, Turing.SetTheory.Axioms.replacementFormula, PalomarI3380.Logic.functionalityFormula,
        Turing.SetTheory.Axioms.functionalityFormula, PalomarI3380.Logic.sourceIff, Turing.Logic.Membership.sourceIff, formula, rename]
      rfl⟩)

theorem i3Axiom {p : Formula} (h : PalomarI3380.Logic.ZFCI3Axiom p) :
    Turing.Theory.I3.ZFCI3Axiom (formula p) := by
  rcases h with h | rfl | rfl
  · exact Turing.Logic.AxiomSet.mem_adjoin_base (Turing.Logic.AxiomSet.mem_adjoin_base (zfAxiom h))
  · exact Turing.Logic.AxiomSet.mem_adjoin_base (Turing.Logic.AxiomSet.mem_adjoin_sentence _ _)
  · exact Turing.Logic.AxiomSet.mem_adjoin_sentence _ _

theorem provable {p : Formula} (h : PalomarI3380.Logic.ZFCI3Provable p) :
    Turing.Theory.I3.ZFCI3Provable (formula p) := by
  obtain ⟨Γ, hΓ, proof⟩ := h
  refine ⟨Γ.map formula, ?_, derivation proof⟩
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact i3Axiom (hΓ _ hp)

end toShared

namespace toStatement

open Turing.Logic.Membership (Formula)

def formula : Formula → PalomarI3380.Logic.Formula
  | .bot => .bot
  | .mem i j => .mem i j
  | .eq i j => .eq i j
  | .and p q => .and (formula p) (formula q)
  | .or p q => .or (formula p) (formula q)
  | .imp p q => .imp (formula p) (formula q)
  | .all p => .all (formula p)
  | .ex p => .ex (formula p)

@[simp] theorem rename (σ : Nat → Nat) (p : Formula) :
    formula (Turing.Logic.Membership.rename σ p) = PalomarI3380.Logic.rename σ (formula p) := by
  induction p generalizing σ <;>
    simp_all only [formula, Turing.Logic.Membership.rename, PalomarI3380.Logic.rename]
  all_goals
    have same : Turing.Logic.Membership.lift σ = PalomarI3380.Logic.lift σ := by
      funext i
      cases i <;> rfl
    rw [same]

@[simp] theorem shift (p : Formula) :
    formula (Turing.Logic.Membership.shift p) = PalomarI3380.Logic.shift (formula p) :=
  rename Nat.succ p

@[simp] theorem subst (t : Nat) (p : Formula) :
    formula (Turing.Logic.Membership.subst t p) = PalomarI3380.Logic.subst t (formula p) :=
  rename (Turing.Logic.Membership.substMap t) p

@[simp] theorem bound (p : Formula) (n : Nat) :
    PalomarI3380.Logic.Bound (formula p) n ↔ Turing.Logic.Membership.Bound p n := by
  induction p generalizing n <;> simp_all only [formula, Turing.Logic.Membership.Bound, PalomarI3380.Logic.Bound]

@[simp] theorem eval {V : Type} (E : V → V → Prop) (p : Formula) (env : Nat → V) :
    PalomarI3380.Logic.eval E (formula p) env ↔ Turing.Logic.Membership.eval E p env := by
  induction p generalizing env <;> simp_all only [formula, Turing.Logic.Membership.eval, PalomarI3380.Logic.eval]
  all_goals rfl

@[simp] theorem shiftContext (Γ : Turing.Logic.Membership.Context) :
    (Turing.Logic.Membership.shiftContext Γ).map formula = PalomarI3380.Logic.shiftContext (Γ.map formula) := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih =>
    simpa only [Turing.Logic.Membership.shiftContext, PalomarI3380.Logic.shiftContext, List.map_cons, shift, List.cons.injEq, true_and]
      using ih

def row : Turing.Logic.Membership.Row → PalomarI3380.Logic.Row
  | .seq Γ p => .seq (Γ.map formula) (formula p)
  | .branches Γ p q r => .branches (Γ.map formula) (formula p) (formula q) (formula r)

theorem derivation {r : Turing.Logic.Membership.Row} (h : Turing.Logic.Membership.ND r) : PalomarI3380.Logic.ND (row r) := by
  induction h with
  | ctx h => exact .ctx (List.mem_map_of_mem h)
  | pc => exact .pc _ _ _
  | ii _ ih => exact .ii ih
  | ie _ _ ih ih' => exact .ie ih ih'
  | «exp» _ ih => exact .exp ih
  | ci _ _ ih ih' => exact .ci ih ih'
  | ce1 _ ih => exact .ce1 ih
  | ce2 _ ih => exact .ce2 ih
  | di1 _ ih => exact .di1 ih
  | di2 _ ih => exact .di2 ih
  | branchPair _ _ ih ih' => exact .branchPair ih ih'
  | de _ _ ih ih' => exact .de ih ih'
  | wk subset _ ih =>
    exact .wk (fun _ hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map_of_mem (subset _ hp)) ih
  | allI _ ih => exact .allI (by simpa only [row, shiftContext] using ih)
  | allE t _ ih => simpa only [row, subst] using PalomarI3380.Logic.ND.allE t ih
  | exI t _ ih => exact .exI t (by simpa only [row, subst] using ih)
  | exE _ _ ih ih' =>
    exact .exE ih (by simpa only [row, List.map_cons, shiftContext, shift] using ih')

@[simp] theorem allPrefix (n : Nat) (p : Formula) :
    formula (Turing.Logic.Membership.allPrefix n p) = PalomarI3380.Logic.allPrefix n (formula p) := by
  induction n <;> simp_all only [formula, Turing.Logic.Membership.allPrefix, PalomarI3380.Logic.allPrefix]

theorem zfAxiom {p : Formula} (h : Turing.Theory.ZF.Axiom p) : PalomarI3380.Logic.Axiom (formula p) := by
  rcases h with fixed | ⟨n, body, h, rfl⟩ | ⟨n, body, h, rfl⟩
  · apply Or.inl
    unfold Turing.Theory.ZF.FixedAxiom at fixed
    unfold PalomarI3380.Logic.FixedAxiom
    rcases fixed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      repeat' first | rfl | (left; rfl) | right
  · exact Or.inr (Or.inl ⟨n, formula body, (bound body _).mpr h, by
      simp only [Turing.SetTheory.Axioms.separationSchema, PalomarI3380.Logic.separationSchema, allPrefix,
        Turing.SetTheory.Axioms.separationFormula, PalomarI3380.Logic.separationFormula, Turing.Logic.Membership.sourceIff,
        PalomarI3380.Logic.sourceIff, formula, rename]
      rfl⟩)
  · exact Or.inr (Or.inr ⟨n, formula body, (bound body _).mpr h, by
      simp only [Turing.SetTheory.Axioms.replacementSchema, PalomarI3380.Logic.replacementSchema, allPrefix,
        Turing.SetTheory.Axioms.replacementFormula, PalomarI3380.Logic.replacementFormula, Turing.SetTheory.Axioms.functionalityFormula,
        PalomarI3380.Logic.functionalityFormula, Turing.Logic.Membership.sourceIff, PalomarI3380.Logic.sourceIff, formula, rename]
      rfl⟩)

theorem i3Axiom {p : Formula} (h : Turing.Theory.I3.ZFCI3Axiom p) :
    PalomarI3380.Logic.ZFCI3Axiom (formula p) := by
  rcases h with (h | rfl) | rfl
  · exact Or.inl (zfAxiom h)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem provable {p : Formula} (h : Turing.Theory.I3.ZFCI3Provable p) :
    PalomarI3380.Logic.ZFCI3Provable (formula p) := by
  obtain ⟨Γ, hΓ, proof⟩ := h
  refine ⟨Γ.map formula, ?_, derivation proof⟩
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact i3Axiom (hΓ _ hp)

end toStatement

@[simp] theorem formula_toShared_toStatement (p : Turing.Logic.Membership.Formula) :
    toShared.formula (toStatement.formula p) = p := by
  induction p <;> simp_all only [toShared.formula, toStatement.formula]

@[simp] theorem formula_toStatement_toShared (p : PalomarI3380.Logic.Formula) :
    toStatement.formula (toShared.formula p) = p := by
  induction p <;> simp_all only [toShared.formula, toStatement.formula]

theorem provable_iff (p : PalomarI3380.Logic.Formula) :
    PalomarI3380.Logic.ZFCI3Provable p ↔ Turing.Theory.I3.ZFCI3Provable (toShared.formula p) :=
  ⟨toShared.provable, fun proof => by simpa only [formula_toStatement_toShared] using toStatement.provable proof⟩

theorem consistent_iff : PalomarI3380.Logic.ZFCI3Consistent ↔ Turing.Theory.I3.ZFCI3Consistent :=
  not_congr (provable_iff .bot)

theorem model_iff {V : Type} (E : V → V → Prop) :
    PalomarI3380.Logic.ZFCI3Model E ↔ Turing.Theory.I3.ZFCI3Model E := by
  constructor
  · intro model p hp s
    simpa only [← toStatement.eval E p s] using model _ (toStatement.i3Axiom hp) s
  · intro model p hp s
    simpa only [← toShared.eval E p s] using model _ (toShared.i3Axiom hp) s

end I3_276.Compatibility
