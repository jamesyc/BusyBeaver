module
public import Turing.Logic.RankSemantics
public import Turing.Logic.Membership.ScopedFormula

open Turing.Logic.Membership

/-! Class-defined graphs with external first-order elementarity. -/
@[expose] public section

namespace Turing.SetTheory.Embeddings

open Turing.Logic.Membership

variable {V : Type u} {E : V → V → Prop}

/-- The graph predicate is supplied by the representation.
The domain and codomain are external predicates on the carrier. -/
structure ClassGraphEmbedding (E : V → V → Prop) (domain codomain : V → Prop)
    (graph : V → V → Prop) where
  map : Subtype domain → Subtype codomain
  represents : ∀ x y, graph x y ↔ ∃ h : domain x, (map ⟨x, h⟩).val = y
  elementary : ∀ {n : Nat} (p : ScopedFormula n) (env : Fin n → Subtype domain),
    p.eval (fun x y : Subtype domain => E x.val y.val) env ↔
    p.eval (fun x y : Subtype codomain => E x.val y.val) (map ∘ env)

variable {domain codomain : V → Prop} {graph : V → V → Prop}

/-- Convert total-assignment elementarity on an inhabited carrier to the
finite-assignment contract. The target contract also handles empty carriers. -/
def ClassGraphEmbedding.ofTotalEnvironment
    (map : Subtype domain → Subtype codomain)
    (represents : ∀ x y, graph x y ↔ ∃ h : domain x, (map ⟨x, h⟩).val = y)
    (inhabited : Nonempty (Subtype domain))
    (preserves : ∀ (p : Formula) (n : Nat), Bound p n → ∀ env : Nat → Subtype domain,
      Turing.Logic.Membership.eval (fun x y : Subtype domain => E x.val y.val) p env ↔
      Turing.Logic.Membership.eval (fun x y : Subtype codomain => E x.val y.val) p (map ∘ env)) :
    ClassGraphEmbedding E domain codomain graph where
  map := map
  represents := represents
  elementary p env := by
    obtain ⟨point⟩ := inhabited
    let total := ScopedFormula.extendEnv env point
    have source := p.eval_extend (fun x y : Subtype domain => E x.val y.val) env point
    have target := p.eval_iff_eval (fun x y : Subtype codomain => E x.val y.val)
      (map ∘ env) (map ∘ total) (fun i => by
        change map (env i) = map (ScopedFormula.extendEnv env point i.val)
        rw [ScopedFormula.extendEnv_at])
    exact source.trans ((preserves p.formula _ p.bound total).trans target.symm)

theorem ClassGraphEmbedding.image_mem (j : ClassGraphEmbedding E domain codomain graph)
    {x y : V} (edge : graph x y) : codomain y := by
  obtain ⟨h, rfl⟩ := (j.represents x y).mp edge
  exact (j.map ⟨x, h⟩).property

/-- The image of the smaller source lies in the smaller target. -/
def ClassGraphEmbedding.ClosedOn (j : ClassGraphEmbedding E domain codomain graph)
    (source target : V → Prop) : Prop :=
  ∀ x : Subtype domain, source x.val → target (j.map x).val

def ClassGraphEmbedding.IsCriticalPoint (j : ClassGraphEmbedding E domain codomain graph)
    (point : Subtype domain) : Prop :=
  Turing.Logic.FirstOrder.Internal.OrdinalLike E point.val ∧ (j.map point).val ≠ point.val ∧
    ∀ x : Subtype domain, E x.val point.val → (j.map x).val = x.val

def ClassGraphEmbedding.restrictMap (j : ClassGraphEmbedding E domain codomain graph)
    {source target : V → Prop} (included : ∀ x, source x → domain x)
    (closed : j.ClosedOn source target) (x : Subtype source) : Subtype target :=
  let point : Subtype domain := ⟨x.val, included x.val x.property⟩
  ⟨(j.map point).val, closed point x.property⟩

theorem ClassGraphEmbedding.restrictMap_spec (j : ClassGraphEmbedding E domain codomain graph)
    {source target : V → Prop} (included : ∀ x, source x → domain x)
    (closed : j.ClosedOn source target) (x : Subtype source) (y : V) :
    graph x.val y ↔ (j.restrictMap included closed x).val = y := by
  rw [j.represents]
  exact ⟨fun ⟨_, same⟩ => same, fun same => ⟨included x.val x.property, same⟩⟩

/-- Equip a closed restriction with its elementarity proof for the two smaller carriers. -/
def ClassGraphEmbedding.restrict (j : ClassGraphEmbedding E domain codomain graph)
    {source target : V → Prop} (included : ∀ x, source x → domain x)
    (closed : j.ClosedOn source target)
    (preserves : ∀ {n : Nat} (p : ScopedFormula n) (env : Fin n → Subtype source),
      p.eval (fun x y : Subtype source => E x.val y.val) env ↔
      p.eval (fun x y : Subtype target => E x.val y.val) (j.restrictMap included closed ∘ env)) :
    ClassGraphEmbedding E source target (fun x y => source x ∧ graph x y) where
  map := j.restrictMap included closed
  elementary := preserves
  represents x y :=
    ⟨fun ⟨h, edge⟩ => ⟨h, (j.restrictMap_spec included closed ⟨x, h⟩ y).mp edge⟩,
      fun ⟨h, eq⟩ => ⟨h, (j.restrictMap_spec included closed ⟨x, h⟩ y).mpr eq⟩⟩

end Turing.SetTheory.Embeddings
