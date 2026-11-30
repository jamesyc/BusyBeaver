module
public import I0469.ChoiceForcingPreservation
public import I0469.SetForcingCheckInfinity
public import I0469.I0FiniteIteration

public section
namespace PalomarI0469.SetForcing
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.Identity (Formula)
open I0Witness

variable {V M : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem equiv_realize (e : V ≃ M) (edges : ∀ a b, a ∈ b ↔ e a ∈ e b)
    {n : Nat} (φ : SetTheorySemisentence n) (env : Fin n → V) : φ.Evalb env ↔ φ.Evalb (e ∘ env) := by
  let f := MembershipFormula.lower φ id Empty.elim
  have left : f.eval (· ∈ ·) env ↔ φ.Evalb env := by
    simpa only [f,Semiformula.Evalb.eq_1,Function.comp_id,Empty.eq_elim] using MembershipFormula.lower_eval (V := V) φ id Empty.elim env
  have right : f.eval (· ∈ ·) (e ∘ env) ↔ φ.Evalb (e ∘ env) := by
    simpa only [f,Semiformula.Evalb.eq_1,Function.comp_id,Empty.eq_elim] using MembershipFormula.lower_eval (V := M) φ id Empty.elim (e ∘ env)
  exact left.symm.trans ((Formula.eval_equiv e (· ∈ ·) (· ∈ ·) edges f env).trans right)

private theorem copy_witness (e : V ≃ M) (edges : ∀ a b, a ∈ b ↔ e a ∈ e b) {height κ W X U g : V}
    (w : Witness height κ W X U g) : Witness (e height) (e κ) (e W) (e X) (e U) (e g) := by
  let env : Fin 6 → V := ![height,κ,W,X,U,g]
  have h := (equiv_realize e edges witnessDataDef env).mp ((witnessData_defines.iff env).mpr w)
  exact (witnessData_defines.iff (e ∘ env)).mp h

/-- A membership end embedding with definable ground image preserves the
specified proper witness when the outer model has no new ordinals and no
new subsets of the old lower rank. This form applies directly to checks
in a forcing quotient whose ground is a relative constructible class. -/
theorem end_embedding_preserves_i0 (j : MembershipEndEmbedding V M) {P : M → Prop}
    [TransitiveClass P] [TransitiveClass.ContainsOmega P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (image : ∀ z : M, P z ↔ ∃ a : V, z = j.toEmbedding a)
    (ordinals : ∀ β : Ordinal M, ∃ α : Ordinal V, (β : M) = j.toEmbedding (α : V))
    {height κ W X U g : V} (w : Witness height κ W X U g)
    (closed : RankStatement.SuccClosed w.heightOrdinal.toOrdinal)
    (noNew : ∀ A ⊆ j.toEmbedding W, ∃ B ⊆ W, A = j.toEmbedding B) :
    Witness (j.toEmbedding height) (j.toEmbedding κ) (j.toEmbedding W) (j.toEmbedding X) (j.toEmbedding U) (j.toEmbedding g) := by
  let lift (a : V) : Subtype P := ⟨j.toEmbedding a,(image _).mpr ⟨a,rfl⟩⟩
  have onto (z : Subtype P) : ∃ a, lift a = z := by
    obtain ⟨a,eq⟩ := (image z.val).mp z.property
    exact ⟨a,Subtype.ext eq.symm⟩
  let e := Equiv.ofBijective lift ⟨fun a b eq => j.toEmbedding.injective (congrArg Subtype.val eq),onto⟩
  have internal := copy_witness e (fun a b => (j.mem_iff a b).symm) w
  let γ := (j.map_ordinal height w.heightOrdinal).toOrdinal
  have closed' : RankStatement.SuccClosed γ := by
    intro β before
    obtain ⟨a,ha,eq⟩ := (j.mem_image_iff (β : M) height).mp before
    let δ := (w.heightOrdinal.of_mem ha).toOrdinal
    have moved := (j.mem_iff (SetTheory.succ a) height).mpr (closed δ ha)
    change SetTheory.succ (β : M) ∈ j.toEmbedding height
    rw [eq,← j.map_succ]
    exact moved
  have hasOrd (β : Ordinal M) : P (β : M) := by
    obtain ⟨α,eq⟩ := ordinals β
    exact (image _).mpr ⟨α,eq⟩
  apply internal.ascends_of_no_new_subsets γ closed' rfl hasOrd
  intro z sub
  obtain ⟨a,_,eq⟩ := noNew z sub
  exact (image z).mpr ⟨a,eq⟩

end PalomarI0469.SetForcing
