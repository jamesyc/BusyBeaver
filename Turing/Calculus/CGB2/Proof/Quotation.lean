module
public import Turing.Calculus.CGB2.BeforeAX.Internal.Quotation
public import Turing.ClassicalProof.Arithmetic.Internal.EnumerationSoundness
@[expose] public section

namespace Turing.Calculus.CGB2.Proof.Quotation
open FirstOrder FirstOrder.Language Turing.ModelMachine.Sigma1
open Turing.ClassicalProof.Named
open Turing.Calculus.CGB2.BeforeAX.Internal
variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pair (a b : Nat) : pairC A (ofNatA A a) (ofNatA A b) = ofNatA A (Turing.ClassicalProof.Named.cPair a b) :=
  (pair_quote hPA a b).trans (congrArg (ofNatA A) (native_pair_logic a b))

theorem imp (a b : Nat) : cIA A (ofNatA A a) (ofNatA A b) = ofNatA A (Turing.ClassicalProof.Named.cI a b) := by
  simp only [cIA, Turing.ClassicalProof.Named.cI, pair hPA, pa_ofNat_mul hPA, pa_ofNat_add hPA]

theorem all (x a : Nat) : cQA A (ofNatA A x) (ofNatA A a) = ofNatA A (Turing.ClassicalProof.Named.cQ x a) := by
  simp only [cQA, Turing.ClassicalProof.Named.cQ, pair hPA, pa_ofNat_mul hPA, pa_ofNat_add hPA]

theorem mem (x y : Nat) : cMA A (ofNatA A x) (ofNatA A y) = ofNatA A (Turing.ClassicalProof.Named.cM x y) := by
  simp only [cMA, Turing.ClassicalProof.Named.cM, pair hPA, pa_ofNat_mul hPA, pa_ofNat_add hPA]

theorem neq (x y : Nat) : cEA A (ofNatA A x) (ofNatA A y) = ofNatA A (Turing.ClassicalProof.Named.cE x y) := by
  simp only [cEA, Turing.ClassicalProof.Named.cE, pair hPA, pa_ofNat_mul hPA, pa_ofNat_add hPA]

theorem a16 (a d h : Nat) :
    cAxA16A A (ofNatA A a) (ofNatA A d) (ofNatA A h) = ofNatA A (Turing.ClassicalProof.Named.cAxA16 a d h) := by
  simp only [cAxA16A, Turing.ClassicalProof.Named.cAxA16, cFA, imp hPA, all hPA]

theorem a5 (a d h : Nat) :
    cAxA5'A A (ofNatA A a) (ofNatA A d) (ofNatA A h) = ofNatA A (Turing.ClassicalProof.Named.cAxA5' a d h) := by
  simp only [cAxA5'A, Turing.ClassicalProof.Named.cAxA5', imp hPA, all hPA]

theorem a2 (d h : Nat) :
    cAxA2A A (ofNatA A d) (ofNatA A h) = ofNatA A (Turing.ClassicalProof.Named.cAxA2 d h) := by
  simp only [cAxA2A, Turing.ClassicalProof.Named.cAxA2, cFA, imp hPA, all hPA, neq hPA]

theorem a7 (a d h u : Nat) :
    cAxA7A A (ofNatA A a) (ofNatA A d) (ofNatA A h) (ofNatA A u) = ofNatA A (Turing.ClassicalProof.Named.cAxA7 a d h u) := by
  simp only [cAxA7A, Turing.ClassicalProof.Named.cAxA7, imp hPA]

theorem gate (a d h : Nat) :
    cAxGA A (ofNatA A a) (ofNatA A d) (ofNatA A h) = ofNatA A (Turing.ClassicalProof.Named.cAxG a d h) := by
  simp only [cAxGA, Turing.ClassicalProof.Named.cAxG, cVMQA, Turing.ClassicalProof.Named.cVMQ, cA34QA, Turing.ClassicalProof.Named.cA34Q, cCoreQA, Turing.ClassicalProof.Named.cCoreQ,
    cHPA, Turing.ClassicalProof.Named.cHP, cHSA, Turing.ClassicalProof.Named.cHS, cSubQA, Turing.ClassicalProof.Named.cSubQ, cHBA, Turing.ClassicalProof.Named.cHB,
    cFA, imp hPA, all hPA, mem hPA, neq hPA]

/-- Every standard Hilbert derivation has an actual arithmetic proof
certificate in every model of PA. -/
theorem proof {p : Nat} (derivation : Turing.ClassicalProof.Named.CGB2Proof p) : CProofA A (ofNatA A p) := by
  induction derivation with
  | ax0 => exact cProofA_zero hPA
  | axA16 a d h => simpa only [a16 hPA] using cProofA_axA16 hPA (ofNatA A a) (ofNatA A d) (ofNatA A h)
  | axA5' a d h => simpa only [a5 hPA] using cProofA_axA5' hPA (ofNatA A a) (ofNatA A d) (ofNatA A h)
  | axA2 d h => simpa only [a2 hPA] using cProofA_axA2 hPA (ofNatA A d) (ofNatA A h)
  | axA7 a d h u hu =>
    simpa only [a7 hPA] using cProofA_axA7 hPA (a := ofNatA A a)
      (d := ofNatA A d) (h := ofNatA A h) (u := ofNatA A u) ((pa_ofNat_le_iff hPA).mpr hu)
  | axG a d h ad ah =>
    simpa only [gate hPA] using cProofA_axG hPA (a := ofNatA A a) (d := ofNatA A d) (h := ofNatA A h)
      (fun same => ad (pa_ofNat_inj hPA same)) (fun same => ah (pa_ofNat_inj hPA same))
  | mp _ _ hi ha => exact cProofA_mp hPA (by simpa only [imp hPA] using hi) ha
  | gen x _ ih => simpa only [all hPA] using cProofA_gen hPA (ofNatA A x) ih

end Turing.Calculus.CGB2.Proof.Quotation
