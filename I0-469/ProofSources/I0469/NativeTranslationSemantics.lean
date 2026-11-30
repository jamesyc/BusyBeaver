module
public import I0469.NativeEffectiveSet
public import I0469.NativeTheory

public section
namespace PalomarI0469.NativeInternalLogic

open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Logic (assign)
open I0451.Logic.Tait
open ZF207.CKernel.Generic (Codes)
open ArithmeticRecode (recode recode_imp recode_mem recode_all recode_equal recode_false)
open ArithmeticDerivation (modelTag_nat)
open NativeFormula (Eval eval_imp eval_mem eval_equal eval_all eval_negation refutation_false)

variable {V : Type} [SetStructure V]

local notation "E" => (fun (x y : V) => x ∈ y)

private theorem read_imp (s : Nat → V) (a b : Nat) :
    Eval E s (ArithmeticDerivation.modelTag 0 a b) ↔ (Eval E s a → Eval E s b) := by
  rw [modelTag_nat]
  exact eval_imp E s _ _

private theorem read_not (irrefl : ∀ x : V, x ∉ x) (s : Nat → V) (p : Nat) :
    Eval E s (recode (cneg p)) ↔ ¬ Eval E s (recode p) := by
  rw [cneg, recode_imp, recode_false, modelTag_nat]
  exact @eval_negation V E irrefl s _

private theorem read_and (irrefl : ∀ x : V, x ∉ x) (s : Nat → V) (p q : Nat) :
    Eval E s (recode (cand p q)) ↔ Eval E s (recode p) ∧ Eval E s (recode q) := by
  classical
  simp [cand, read_not irrefl, read_imp, Classical.not_imp]

private theorem read_all (s : Nat → V) (label p : Nat) :
    Eval E s (ArithmeticDerivation.modelTag 2 label p) ↔ ∀ x, Eval E (assign s label x) p := by
  rw [modelTag_nat]
  exact eval_all E s _ _

private theorem read_atom (s : Nat → V) (r : (ℒₛₑₜ).Rel 2) (a b : Nat) :
    Eval E s (recode (atomL (Encodable.encode r) a b)) ↔
      Tarski.Structure.rel r (![s a, s b] : Fin 2 → V) := by
  cases r
  · rw [show Encodable.encode Language.Set.Rel.eq = 0 from rfl, atomL, if_pos (rfl : (0 : Nat) = 0)]
    change Eval E s (recode (eqc a b)) ↔ s a = s b
    rw [recode_equal, modelTag_nat]
    exact eval_equal E s _ _
  · rw [show Encodable.encode Language.Set.Rel.mem = 1 from rfl, atomL, if_neg (by decide : (1 : Nat) ≠ 0)]
    change Eval E s (recode (mem a b)) ↔ s a ∈ s b
    rw [recode_mem, modelTag_nat]
    exact eval_mem E s _ _

theorem read_atom_code {n : Nat} (params : Nat) (r : (ℒₛₑₜ).Rel 2)
    (terms : Fin 2 → SyntacticSemiterm ℒₛₑₜ n) :
    let a := atomL (Encodable.encode r) (vlab (penv params) (poff params) (⌜terms 0⌝ : Nat))
      (vlab (penv params) (poff params) (⌜terms 1⌝ : Nat))
    tr params (⌜(.rel r terms : SetTheorySemiproposition n)⌝ : Nat) = posPair a ∧
      tr params (⌜(.nrel r terms : SetTheorySemiproposition n)⌝ : Nat) = negPair a := by
  let packed : SemitermVec Nat ℒₛₑₜ 2 n := fun i => ⌜terms i⌝
  have domain := codeIn_rel_quote (V := Nat) (L := ℒₛₑₜ) r
  have q0 := SemitermVec.val_nth_eq packed 0
  have q1 := SemitermVec.val_nth_eq packed 1
  have code := quote_rel_def (V := Nat) (L := ℒₛₑₜ) r
  simp only [natCast_nat, Fin.val_zero, Fin.val_one] at q0 q1 code
  constructor
  · rw [Semiformula.quote_rel, tr_rel domain packed.isUTermVec]
    simp only [atom, q0, q1, code]
    rfl
  · rw [Semiformula.quote_nrel, tr_nrel domain packed.isUTermVec]
    simp only [atom, q0, q1, code]
    rfl

private theorem atom_meaning (s : Nat → V) {n : Nat} (env offset : Nat) (r : (ℒₛₑₜ).Rel 2)
    (terms : Fin 2 → SyntacticSemiterm ℒₛₑₜ n) :
    Eval E s (recode (atomL (Encodable.encode r) (vlab env offset (⌜terms 0⌝ : Nat)) (vlab env offset (⌜terms 1⌝ : Nat)))) ↔
      Tarski.Structure.rel r (fun i => (terms i).val (fun j => s env.[j.val]) (fun j => s (ylab (offset + j)))) := by
  have reads (term : SyntacticSemiterm ℒₛₑₜ n) : s (vlab env offset (⌜term⌝ : Nat)) =
      term.val (fun j => s env.[j.val]) (fun j => s (ylab (offset + j))) := by
    cases term with
    | bvar i => simp
    | fvar i => simp
    | func fn _ => exact nomatch fn
  rw [read_atom, reads (terms 0), reads (terms 1), Matrix.fun_eq_vec_two (fun i =>
    (terms i).val (fun j => s env.[j.val]) (fun j => s (ylab (offset + j))))]

private def Binders (env depth family n : Nat) : Prop :=
  ∀ i : Fin n, ∃ d < depth, env.[i.val] = xlab family d

private theorem binders_extend {env depth family n : Nat} (earlier : Binders env depth family n) :
    Binders (xlab family depth ∷ env) (depth + 1) family (n + 1) := by
  intro i
  cases i using Fin.cases with
  | zero => exact ⟨depth, Nat.lt_succ_self _, by simp⟩
  | succ i =>
    obtain ⟨d, below, eq⟩ := earlier i
    exact ⟨d, below.trans (Nat.lt_succ_self _), by simpa only [Fin.val_succ, nth_adjoin_succ] using eq⟩

private theorem bind_values {env depth family n : Nat} (earlier : Binders env depth family n) (s : Nat → V) (x : V) :
    (fun i : Fin (n + 1) => assign s (xlab family depth) x ((xlab family depth ∷ env).[i.val])) =
      x :> (fun i : Fin n => s env.[i.val]) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [assign]
  | succ i =>
    obtain ⟨d, below, eq⟩ := earlier i
    have different : env.[i.val] ≠ xlab family depth := by
      rw [eq]
      exact fun h => below.ne (xlab_inj.mp h).2
    simp [assign, different, Fin.val_succ, nth_adjoin_succ]

private theorem free_values (s : Nat → V) (x : V) (family depth offset : Nat) :
    (fun i => assign s (xlab family depth) x (ylab (offset + i))) = fun i => s (ylab (offset + i)) := by
  funext i
  simp [assign, (xlab_ne_ylab family depth (offset + i)).symm]

/-- Both polarities of the reused sequent compiler retain their
membership semantics after changing the literal packing order. -/
private theorem translation_eval {n : Nat} (p : SetTheorySemiproposition n) (irrefl : ∀ x : V, x ∉ x)
    (env depth offset family : Nat) (earlier : Binders env depth family n) (s : Nat → V) :
    let pair := tr ⟪env, depth, offset, family⟫ (⌜p⌝ : Nat)
    let truth := p.Eval (fun i => s env.[i.val]) (fun i => s (ylab (offset + i)))
    (Eval E s (recode (π₁ pair)) ↔ truth) ∧ (Eval E s (recode (π₂ pair)) ↔ ¬ truth) := by
  classical
  induction p using Semiformula.rec' generalizing env depth s with
  | hverum =>
    have falseCode : ¬ Eval E s 1 := @refutation_false V E irrefl s
    simp [Semiformula.quote_verum, tr_verum, posPair, read_not irrefl, recode_false,
      falseCode, LogicalConnective.HomClass.map_top]
  | hfalsum =>
    have falseCode : ¬ Eval E s 1 := @refutation_false V E irrefl s
    simp [Semiformula.quote_falsum, tr_falsum, negPair, read_not irrefl, recode_false,
      falseCode, LogicalConnective.HomClass.map_bot]
  | hrel r terms =>
    cases r with
    | eq =>
      rw [(read_atom_code _ _ terms).1]
      simp [posPair, read_not irrefl, Semiformula.eval_rel', Function.comp_def]
      exact ⟨atom_meaning s env offset .eq terms, not_congr (atom_meaning s env offset .eq terms)⟩
    | mem =>
      rw [(read_atom_code _ _ terms).1]
      simp [posPair, read_not irrefl, Semiformula.eval_rel', Function.comp_def]
      exact ⟨atom_meaning s env offset .mem terms, not_congr (atom_meaning s env offset .mem terms)⟩
  | hnrel r terms =>
    cases r with
    | eq =>
      rw [(read_atom_code _ _ terms).2]
      simp [negPair, read_not irrefl, Semiformula.eval_nrel', Function.comp_def]
      exact ⟨not_congr (atom_meaning s env offset .eq terms), atom_meaning s env offset .eq terms⟩
    | mem =>
      rw [(read_atom_code _ _ terms).2]
      simp [negPair, read_not irrefl, Semiformula.eval_nrel', Function.comp_def]
      exact ⟨not_congr (atom_meaning s env offset .mem terms), atom_meaning s env offset .mem terms⟩
  | hand p q hp hq =>
    have left := hp env depth earlier s
    have right := hq env depth earlier s
    have wp := (Semiformula.quote_isSemiformula (V := Nat) p).isUFormula
    have wq := (Semiformula.quote_isSemiformula (V := Nat) q).isUFormula
    simp [Semiformula.quote_and, tr_and wp wq, posPair, read_not irrefl, read_and irrefl, left.1, right.1,
      LogicalConnective.HomClass.map_and]
  | hor p q hp hq =>
    have left := hp env depth earlier s
    have right := hq env depth earlier s
    have wp := (Semiformula.quote_isSemiformula (V := Nat) p).isUFormula
    have wq := (Semiformula.quote_isSemiformula (V := Nat) q).isUFormula
    simp [Semiformula.quote_or, tr_or wp wq, negPair, read_not irrefl, read_and irrefl, left.2, right.2,
      LogicalConnective.HomClass.map_or, not_or, imp_iff_not_or]
  | hall p hp | hexs p hp =>
    have wp := (Semiformula.quote_isSemiformula (V := Nat) p).isUFormula
    have body (x : V) := hp (xlab family depth ∷ env) (depth + 1) (binders_extend earlier)
      (assign s (xlab family depth) x)
    simp only [bind_values earlier, free_values] at body
    simp [Semiformula.quote_all, Semiformula.quote_ex, tr_all wp, tr_exs wp, posPair, negPair, step_mk,
      pfam_mk, pdep_mk, read_not irrefl, read_all, (fun x => (body x).1), (fun x => (body x).2),
      Semiformula.eval_all, Semiformula.eval_ex, Classical.not_forall]

/-- Standard semantic readback for the closed formula compiled by the
decidable presentation of the search theory. -/
theorem sentence_eval [Nonempty V] (irrefl : ∀ x : V, x ∉ x) (s : Nat → V)
    (σ : SetTheorySentence) :
    Eval E s (recode (chiS 0 (⌜σ⌝ : Nat))) ↔
      V↓[ℒₛₑₜ] ⊧ σ := by
  have nowhere : Binders (0 : Nat) 0 0 0 := fun i => Fin.elim0 i
  have reading := (translation_eval (Rewriting.emb σ) irrefl 0 0 0 0 nowhere s).1
  simpa only [Sentence.quote_def, chiS, Semiformula.eval_emb, models_iff, Semiformula.Realize,
    show (fun i : Fin 0 => s ((0 : Nat).[i.val])) = ![] from Subsingleton.elim _ _] using reading

/-- The effective search presentation adds only theorems of the exact
native membership theory. -/
theorem searched_weaker_than_native : searchedTheory ⪯ NativeTheory.theory :=
  WeakerThan.ofAxm! fun mem => by
    apply SetTheory.complete.{0}
    intro M _ _ _
    let env : Nat → M := fun _ => Classical.arbitrary M
    have encoded := searched_theorem_compiles (V := Nat) (Entailment.by_axm mem)
    have proof := (ArithmeticDerivation.derives_nat _).mp encoded
    exact (sentence_eval NativeTheory.models_irreflexive env _).mp (NativeTheory.models_derivation proof env)

/-- Irreflexivity is a theorem of the decidable search presentation.
The sequent compiler uses a fresh bound label, and the native proof
reduces its self-membership to the literal contradiction code. -/
theorem searched_proves_irreflexivity : searchedTheory ⊢ NativeTheory.irreflexivity := by
  let label := xlab (0 : Nat) 0
  let args : Fin 2 → SyntacticSemiterm ℒₛₑₜ 1 := ![#0, #0]
  let body : SetTheorySemiproposition 1 := .nrel Language.Set.Rel.mem args
  have wellFormed := (Semiformula.quote_isSemiformula (V := Nat) body).isUFormula
  have literal : chiS 0 (⌜NativeTheory.irreflexivity⌝ : Nat) = all label (cneg (mem label label)) := by
    rw [Sentence.quote_def, chiS]
    change π₁ (tr ⟪0, 0, 0, 0⟫ (⌜∀¹ body⌝ : Nat)) = _
    rw [Semiformula.quote_all, tr_all wellFormed, posPair, pi₁_pair]
    rw [(read_atom_code (step (⟪0, 0, 0, 0⟫ : Nat)) Language.Set.Rel.mem args).2]
    simp [args, label, negPair, step_mk, atomL, show Encodable.encode Language.Set.Rel.mem = 1 from rfl]
  apply searched_theorem_of_compiled
  rw [literal, recode_all]
  apply ArithmeticDerivation.Derivable.generalize
  simpa only [cneg, recode_imp, recode_mem, recode_false, ArithmeticDerivation.modelCodes, Codes.neg] using
    ArithmeticDerivation.derives_irreflexivity label (lt_xlab 0 0).ne

end PalomarI0469.NativeInternalLogic
