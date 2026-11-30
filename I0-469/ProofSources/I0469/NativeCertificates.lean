module
public import I0469.NativeDerivation

@[expose] public section
namespace PalomarI0469.ProofWords
open NativeFormula (imp all)
open AXOutput (encoding)

/-- A finite derivation certificate. The two emitted words have fixed
codes, and an AX head is selected by its list index. -/
inductive Certificate where
  | truth
  | choice
  | rank
  | head (a b c x index : Nat)
  | bundle (a b c : Nat)
  | generalize (label : Nat) (proof : Certificate)
  | detach (consequent : Nat) (antecedent implication : Certificate)

def Certificate.check : Certificate → Option Nat
  | .truth => some 0
  | .choice => some ExtraOutput.choiceCode
  | .rank => some ExtraOutput.rankCode
  | .head a b c x index => (encoding.heads a b c x)[index]?
  | .bundle a b c => if c = a ∨ c = b then none else some (encoding.bundle a b c)
  | .generalize label proof => proof.check.map (all label)
  | .detach consequent antecedent implication => do
    let a ← antecedent.check
    let q ← implication.check
    if q = imp a consequent then some consequent else none

theorem Certificate.sound {tree : Certificate} {f : Nat} (checked : tree.check = some f) : Derives f := by
  induction tree generalizing f with
  | truth =>
    have eq : 0 = f := Option.some.inj checked
    exact eq ▸ Derives.truth
  | choice =>
    have eq : ExtraOutput.choiceCode = f := Option.some.inj checked
    exact eq ▸ Derives.choice
  | rank =>
    have eq : ExtraOutput.rankCode = f := Option.some.inj checked
    exact eq ▸ Derives.rank
  | head a b c x i => exact .head a b c x f (List.mem_iff_getElem?.mpr ⟨i, checked⟩)
  | bundle a b c =>
    by_cases fresh : c = a ∨ c = b
    · simp [Certificate.check, fresh] at checked
    · have eq : encoding.bundle a b c = f := by simpa [Certificate.check, fresh] using checked
      exact eq ▸ Derives.bundle a b c (fun e => fresh (.inl e)) (fun e => fresh (.inr e))
  | generalize label proof ih =>
    cases answer : proof.check with
    | none => simp [Certificate.check, answer] at checked
    | some body =>
      have eq : all label body = f := by simpa [Certificate.check, answer] using checked
      exact eq ▸ Derives.gen label body (ih answer)
  | detach consequent antecedent implication ihA ihI =>
    simp only [Certificate.check] at checked
    obtain ⟨a, ac, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨q, ic, test⟩ := Option.bind_eq_some_iff.mp rest
    by_cases matchCode : q = imp a consequent
    · have eq : consequent = f := by simpa [matchCode] using test
      exact eq ▸ Derives.mp (ihA ac) (matchCode ▸ ihI ic)
    · simp [matchCode] at test

theorem Derives.certificate {f : Nat} (proof : Derives f) : ∃ cert : Certificate, cert.check = some f := by
  induction proof with
  | truth => exact ⟨.truth, rfl⟩
  | choice => exact ⟨.choice, rfl⟩
  | rank => exact ⟨.rank, rfl⟩
  | head a b c x f member =>
    obtain ⟨i, eq⟩ := List.mem_iff_getElem?.mp member
    exact ⟨.head a b c x i, eq⟩
  | bundle a b c ca cb => exact ⟨.bundle a b c, by simp [Certificate.check, ca, cb]⟩
  | gen label _ _ ih =>
    obtain ⟨w, check⟩ := ih
    exact ⟨.generalize label w, by simp [Certificate.check, check]⟩
  | @mp _ b _ _ left right =>
    obtain ⟨a, ha⟩ := left
    obtain ⟨q, hq⟩ := right
    exact ⟨.detach b a q, by simp [Certificate.check, ha, hq]⟩

theorem derives_iff_certificate (f : Nat) : Derives f ↔ ∃ cert : Certificate, cert.check = some f :=
  ⟨Derives.certificate, fun ⟨_, check⟩ => Certificate.sound check⟩

end PalomarI0469.ProofWords
