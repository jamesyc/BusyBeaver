module
import Turing.Logic.ProofTransfer
open Turing.Logic.ProofTransfer

example (P : Nat → Nat → Prop) : ProofCompiler P P where
  sentence := id
  proof := id
  sentence_computable := Computable.id
  proof_computable := Computable.id
  correct := fun _ _ h => h

example {a b c : Nat → Nat → Prop} (f : ProofCompiler a b) (g : ProofCompiler b c) :
    DerivationPreservation (g.sentence ∘ f.sentence) (fun p => ∃ d, a d p) (fun q => ∃ e, c e q) :=
  (f.comp g).preserves_derivations
