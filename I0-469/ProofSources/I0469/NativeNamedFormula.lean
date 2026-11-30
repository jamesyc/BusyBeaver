module
public import I0469.ArithmeticRecode
public import I0469.ArithmeticRules
public import I0451.Logic.NamedProofs

public section
namespace PalomarI0469.NativeFormula

open I0451.Logic (NamedFormula)
open ArithmeticDerivation (modelTag_nat)
open ArithmeticRecode (recode recode_zero recode_imp recode_mem recode_equal recode_all)
open M6.Source.Cantor (pair pair_decode)

/-- Every native word round trips through the transposed formula decoder. -/
theorem code_decode (n : Nat) : code (decode n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases empty : n = 0
    · subst n
      rw [decode, dif_pos rfl] <;> rfl
    have bounds := I0451.Logic.decode_bounds (n / 4)
    have aBelow : (M6.Source.Cantor.decode (n / 4)).1 < n := by omega
    have bBelow : (M6.Source.Cantor.decode (n / 4)).2 < n := by omega
    have remainder : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rw [decode, dif_neg empty]
    rcases remainder with zero | one | two | three
    · simp only [zero, code, imp, tagged, ih _ aBelow, ih _ bBelow, pair_decode]
      omega
    · simp only [one, code, mem, tagged, pair_decode]
      omega
    · simp only [two, code, all, tagged, ih _ aBelow, pair_decode]
      omega
    · simp only [three, code, equal, tagged, pair_decode]
      omega

/-- The native formula tree shares the reference's named syntax. Only
the packed code needs the verified transposition. -/
@[expose] def named : Formula → NamedFormula
  | .truth => .truth
  | .mem a b => .mem a b
  | .equal a b => .equal a b
  | .imp a b => .imp (named a) (named b)
  | .all a b => .all a (named b)

theorem named_code (f : Formula) : recode (named f).code = code f := by
  induction f with
  | truth => exact recode_zero
  | mem => simp only [named, NamedFormula.code, recode_mem, modelTag_nat, code, mem]
  | equal => simp only [named, NamedFormula.code, recode_equal, modelTag_nat, code, equal]
  | all a b hb => simp only [named, NamedFormula.code, recode_all, modelTag_nat, code, all, hb]
  | imp a b ha hb => simp only [named, NamedFormula.code, recode_imp, modelTag_nat, code, imp, ha, hb]

theorem decode_named_code (n : Nat) : recode (named (decode n)).code = n :=
  (named_code (decode n)).trans (code_decode n)

end PalomarI0469.NativeFormula
