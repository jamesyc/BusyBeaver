/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import Turing.SetTheory.Choice.Pointed
public import Turing.SetTheory.Graphs.FoundationSyntax

/-! A Foundation sentence for pointed dependent choice. -/
@[expose] public section

namespace Turing.SetTheory.Choice

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem at_eval (g x y : V) : atDef.Eval ![g,x,y] Empty.elim ↔ ⟨x, y⟩ₖ ∈ g :=
  by simpa [← Semiformula.Evalb.eq_1] using (at_defines.iff ![g, x, y])

def pointedSentence : SetTheorySentence :=
  “∀ r X a, (∀ p ∈ r, ∃ x ∈ X, ∃ y ∈ X, !kpair.dfn p x y) → a ∈ X →
    (∀ x ∈ X, ∃ y ∈ X, !atDef r x y) →
    ∃ w f c z, !isω w ∧ !function.dfn f X w ∧ c ∈ f ∧ !isEmpty z ∧
      !atDef c z a ∧
      (∀ n ∈ w, ∀ s, !succ.dfn s n → ∀ x y,
        !atDef c n x → !atDef c s y →
        !atDef r x y)”

theorem models_iff_pointed : V↓[ℒₛₑₜ] ⊧ pointedSentence ↔ PointedDC V := by
  simp [pointedSentence, models_iff, PointedDC, PointedRelation, subset_def, mem_prod_iff, kpair.defined.iff,
    ω.defined.iff, function.defined.iff, IsEmpty.defined.iff, succ.defined.iff, at_eval, zero_def, function_def]

/-- ZF with pointed dependent choice over its own ω. -/
def zfPointedDC : SetTheory := 𝗭𝗙 ∪ {pointedSentence}

theorem models_zfPointedDC_iff {M : Type} [SetStructure M] [Nonempty M] :
    M↓[ℒₛₑₜ] ⊧* zfPointedDC ↔
      ∃ zf : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙, letI := zf; PointedDC M := by
  change M↓[ℒₛₑₜ] ⊧* (𝗭𝗙 ∪ {pointedSentence}) ↔ _
  rw [Semantics.ModelsSet.union_iff, Semantics.ModelsSet.singleton_iff]
  constructor
  · rintro ⟨zf, choice⟩
    letI := zf
    exact ⟨zf, models_iff_pointed.mp choice⟩
  · rintro ⟨zf, choice⟩
    letI := zf
    exact ⟨zf, models_iff_pointed.mpr choice⟩

end Turing.SetTheory.Choice
