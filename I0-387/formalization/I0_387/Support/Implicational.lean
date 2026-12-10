module
public meta import Lean.Elab.Command

@[expose] public section

/-! Compile a closed implicational natural-deduction term to the Hilbert
K and S axioms and modus ponens. The constructor may be a native numeric
formula constructor. No decoding or injectivity assumption is used. -/
namespace I0_387.Implicational
variable {α : Type} (arr : α → α → α)

inductive Proof (Γ : List α) : α → Prop
  | hyp {p} : p ∈ Γ → Proof Γ p
  | k (p q) : Proof Γ (arr p (arr q p))
  | s (p q r) : Proof Γ (arr (arr p (arr q r)) (arr (arr p q) (arr p r)))
  | mp {p q} : Proof Γ (arr p q) → Proof Γ p → Proof Γ q

variable {arr} {Γ : List α}

private theorem ident (p : α) : Proof arr Γ (arr p p) :=
  .mp (.mp (.s p (arr p p) p) (.k p (arr p p))) (.k p p)

private theorem weaken {a b : α} (h : Proof arr Γ b) : Proof arr Γ (arr a b) :=
  .mp (.k b a) h

theorem abstract {a b : α} (h : Proof arr (a::Γ) b) : Proof arr Γ (arr a b) := by
  induction h with
  | hyp h =>
    rcases List.mem_cons.mp h with rfl | old
    · exact ident _
    · exact weaken (.hyp old)
  | k p q => exact weaken (.k p q)
  | s p q r => exact weaken (.s p q r)
  | @mp p q _ _ hf ha => exact .mp (.mp (.s a p q) hf) ha

theorem variableAt (i : Nat) (inRange : i < Γ.length) : Proof arr Γ Γ[i] :=
  .hyp (List.getElem_mem inRange)

theorem applyClosed {p : α} (proof : Proof arr [] p) (prov : α → Prop)
    (k : ∀ a b, prov (arr a (arr b a)))
    (s : ∀ a b c, prov (arr (arr a (arr b c)) (arr (arr a b) (arr a c))))
    (mp : ∀ {a b}, prov (arr a b) → prov a → prov b) : prov p := by
  have use {L q} (h : Proof arr L q) (ctx : ∀ u ∈ L, prov u) : prov q := by
    induction h with
    | hyp inL => exact ctx _ inL
    | k p q => exact k p q
    | s p q r => exact s p q r
    | mp _ _ ih₁ ih₂ => exact mp ih₁ ih₂
  exact use proof (by simp)

open Lean in
private meta partial def elaborateTerm (env : List Name) (term : TSyntax `term) :
    MacroM (TSyntax `term) := do
  match term with
  | `(fun $x:ident => $body:term) =>
    let h ← elaborateTerm (x.getId :: env) body
    `(abstract $h)
  | `(($body:term)) => elaborateTerm env body
  | `($x:ident) =>
    let i := env.idxOf x.getId
    if i ≥ env.length then Macro.throwErrorAt x "unbound proof variable"
    `(variableAt $(quote i) (by change $(quote i) < $(quote env.length); decide))
  | `($f:term $args:term*) =>
    let f ← elaborateTerm env f
    args.foldlM (fun h arg => do
      let x ← elaborateTerm env arg
      `(Proof.mp $h $x)) f
  | _ => Macro.throwErrorAt term "expected a bound variable, application or lambda"

macro "impProof% " t:term : term => elaborateTerm [] t

end I0_387.Implicational
