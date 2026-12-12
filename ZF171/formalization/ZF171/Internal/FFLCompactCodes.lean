module
public import ZF171.Internal.CompactSyntax
public import ZF171.Internal.FFLArithmetic
public import Turing.Calculus.SevenHead.Internal.Codes

/-! The compact source uses the second summand in Cantor pairing, whereas the
arithmetic library uses the first. This dictionary proves the swap on the
whole arithmetic model, using the defining quadratic equation. -/
@[expose] public section
namespace ZF171.FFLCompactCodes
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic ZF171.FFLArithmetic
open Turing.ClassicalProof.Arithmetic Turing.ClassicalProof.Arithmetic.PAM
open Turing.ClassicalProof.Arithmetic.Internal

variable {V : Type}

def wrap (a : V) : PAM V := ⟨a⟩

@[simp] theorem wrap_raw (a : V) : (wrap a).raw = a := rfl

theorem wrap_inj {x y : V} : wrap x = wrap y ↔ x = y :=
  ⟨fun h => congrArg PAM.raw h, congrArg wrap⟩

variable [ORingStructure V]

@[simp] theorem raw_add (x y : PAM V) : (x+y).raw = x.raw+y.raw := rfl
@[simp] theorem raw_mul (x y : PAM V) : (x*y).raw = x.raw*y.raw := rfl
@[simp] theorem raw_zero : (0 : PAM V).raw = 0 := rfl
variable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAModel V := FFLArithmetic.namedModel

@[simp] theorem raw_one : (1 : PAM V).raw = 1 := by change (0 : V) + 1 = 1; rw [zero_add]
@[simp] theorem raw_nat (n : Nat) : (n : PAM V).raw = (n : V) := by
  induction n with
  | zero => simp only [Nat.cast_zero, raw_zero]
  | succ n ih => simp only [Nat.cast_succ, raw_add, raw_one, ih]
@[simp] theorem raw_two : (2 : PAM V).raw = (2 : V) := by
  simpa only [Nat.cast_ofNat] using raw_nat (V := V) 2
@[simp] theorem raw_three : (3 : PAM V).raw = (3 : V) := by
  simpa only [Nat.cast_ofNat] using raw_nat (V := V) 3
@[simp] theorem raw_four : (4 : PAM V).raw = (4 : V) := by
  simpa only [Nat.cast_ofNat] using raw_nat (V := V) 4

theorem wrap_le {a b : V} : wrap a ≤ wrap b ↔ a ≤ b := by
  change (∃ k : PAM V, wrap a + k = wrap b) ↔ a ≤ b
  constructor
  · rintro ⟨k, hk⟩
    have h := congrArg PAM.raw hk
    change a + k.raw = b at h
    exact h ▸ (by simp)
  · intro h
    obtain ⟨c, hc⟩ := exists_add_of_le h
    exact ⟨wrap c, PAM.ext hc.symm⟩

theorem wrap_lt {a b : V} : wrap a < wrap b ↔ a < b := by
  have h : wrap a + 1 = wrap (a+1) := by apply PAM.ext; simp only [raw_add, raw_one, wrap_raw]
  change wrap a + 1 ≤ wrap b ↔ a < b
  rw [h, wrap_le, Arithmetic.succ_le_iff_lt]

theorem raw_cantor (a b : V) :
    (mPair (wrap b) (wrap a)).raw = Turing.Internal.cantor a b := by
  apply Turing.Internal.cantor_eq_iff.mpr
  have h := congrArg PAM.raw (two_mul_mPair (wrap b) (wrap a))
  have e : 2 * (mPair (wrap b) (wrap a)).raw =
      2*b + (b+a) * (b+a+1) := by simpa only [raw_add, raw_mul, raw_two, raw_one, wrap_raw] using h
  rw [e]
  ring

theorem wrap_imp (a b : V) : wrap (Turing.Internal.imp a b) =
    CompactSyntax.imp (wrap a) (wrap b) := by
  apply PAM.ext
  simp only [Turing.Internal.imp, CompactSyntax.imp, wrap_raw, raw_mul, raw_four, raw_cantor]

theorem wrap_mem (a b : V) : wrap (Turing.Internal.mem a b) =
    CompactSyntax.mem (wrap a) (wrap b) := by
  apply PAM.ext
  simp only [Turing.Internal.mem, CompactSyntax.mem, wrap_raw, raw_mul, raw_four, raw_cantor, raw_add, raw_one]

theorem wrap_all (a p : V) : wrap (Turing.Internal.all a p) =
    CompactSyntax.all (wrap a) (wrap p) := by
  apply PAM.ext
  simp only [Turing.Internal.all, CompactSyntax.all, wrap_raw, raw_mul, raw_four, raw_cantor, raw_add, raw_two]

theorem wrap_eqc (a b : V) : wrap (Turing.Internal.eqc a b) =
    CompactSyntax.eqc (wrap a) (wrap b) := by
  apply PAM.ext
  simp only [Turing.Internal.eqc, CompactSyntax.eqc, wrap_raw, raw_mul, raw_four, raw_cantor, raw_add, raw_three]

end ZF171.FFLCompactCodes
