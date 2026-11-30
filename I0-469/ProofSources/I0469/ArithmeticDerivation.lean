module
public import I0469.NativeHilbert
public import I0451.ArithmeticCantor
public import I0451.ArithmeticSequence

@[expose] public section
namespace PalomarI0469.ArithmeticDerivation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization (cantor cantorDef cantor_cast)
open ZF207.CKernel.Generic (Codes)
open SymbolicFormula (Value)

def tagDef (tag : Nat) : 𝚺ᴬ₁.Semisentence 3 :=
  .mkSigma “out a b. ∃ p, !cantorDef p b a ∧ out = 4 * p + ↑(tag)”

namespace ArithmeticValue

/-- An arithmetic graph for the existing symbolic values. The constructors
remain symbolic, including the two closed numbers emitted by EXTRA. -/
def graph : Value → 𝚺ᴬ₁.Semisentence 10
  | .input i => .mkSigma “out. out = !!#i.succ”
  | .number n => .mkSigma “out. out = ↑(n)”
  | .packed a b =>
    let left := graph a
    let right := graph b
    .mkSigma “out. ∃ x y, !left x ⋯ ∧ !right y ⋯ ∧ !cantorDef out x y”
  | .tagged tag a b =>
    let left := graph a
    let right := graph b
    .mkSigma “out. ∃ x y, !left x ⋯ ∧ !right y ⋯ ∧ !(tagDef tag) out x y”

def graphOn {n : Nat} (value : Value) (slots : Fin 10 → Fin n) : 𝚺ᴬ₁.Semisentence n :=
  (graph value).rew (Rew.subst (fun i => #(slots i)))

end ArithmeticValue

def expressionCodes : Codes Value :=
  ⟨.tagged 0, .tagged 1, .tagged 3, .tagged 2, .number 1⟩

def headSlots : Fin 10 → Fin 5 := ![0, 1, 2, 3, 4, 1, 1, 1, 1, 1]
def bundleSlots : Fin 10 → Fin 4 := ![0, 1, 2, 3, 1, 1, 1, 1, 1, 1]

def headGraphs : List Value → 𝚺ᴬ₁.Semisentence 5
  | [] => .mkSigma “out a b c x. ⊥”
  | expr :: rest => .mkSigma ((ArithmeticValue.graphOn expr headSlots).val ⋎ (headGraphs rest).val)

def headsDef : 𝚺ᴬ₁.Semisentence 5 :=
  headGraphs ((NativeHilbert.template expressionCodes).heads (.input 0) (.input 1) (.input 2) (.input 3))

def bundleDef : 𝚺ᴬ₁.Semisentence 4 :=
  ArithmeticValue.graphOn ((NativeHilbert.template expressionCodes).bundle (.input 0) (.input 1) (.input 2)) bundleSlots

def closedGraph (value : Value) : 𝚺ᴬ₁.Semisentence 1 := ArithmeticValue.graphOn value (fun _ => 0)

abbrev choiceTerm : Value := ExtraOutput.afterChoice 1
abbrev rankTerm : Value := ExtraOutput.afterRank 1

def lineDef : 𝚺ᴬ₁.Semisentence 3 :=
  .mkSigma “f book line.
    f = 0 ∨ !(closedGraph choiceTerm) f ∨ !(closedGraph rankTerm) f ∨
    (∃ a b c x, !headsDef f a b c x) ∨
    (∃ a b c, c ≠ a ∧ c ≠ b ∧ !bundleDef f a b c) ∨
    (∃ label, ∃ prior < line, ∃ a, !znthDef a book prior ∧ !(tagDef 2) f label a) ∨
    (∃ i < line, ∃ j < line, ∃ a p, !znthDef a book i ∧ !znthDef p book j ∧ !(tagDef 0) p a f)”

def derivesDef : 𝚺ᴬ₁.Semisentence 1 :=
  .mkSigma “formula. ∃ book length, :Seq book ∧ !lhDef length book ∧
    (∃ line < length, !znthDef formula book line) ∧
    ∀ line < length, ∃ f, !znthDef f book line ∧ !lineDef f book line”

def refutable : 𝚺ᴬ₁.Sentence :=
  Bounding.HierarchySymbol.Semiformula.rew (Rew.subst ![(↑(1 : Nat) : ArithmeticSemiterm Empty 0)]) derivesDef

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def modelTag (tag : Nat) (a b : V) : V := 4 * cantor b a + (tag : V)

noncomputable def modelCodes : Codes V := ⟨modelTag 0, modelTag 1, modelTag 3, modelTag 2, 1⟩

theorem tagDef_eval (t : Nat) (out a b : V) : (tagDef t).val.Evalb ![out, a, b] ↔ out = modelTag t a b := by
  simp [tagDef, modelTag, I0451.Arithmetization.cantor_defined.iff, numeral_eq_natCast]

namespace ArithmeticValue

noncomputable def modelEval (s : Fin 9 → V) : Value → V
  | .input i => s i
  | .number n => (n : V)
  | .packed a b => cantor (modelEval s a) (modelEval s b)
  | .tagged tag a b => modelTag tag (modelEval s a) (modelEval s b)

theorem graph_eval (value : Value) (v : Fin 10 → V) : (graph value).val.Evalb v ↔ v 0 = modelEval (v ·.succ) value := by
  induction value generalizing v with
  | input i => simp [graph, modelEval]
  | number n => simp [graph, modelEval, numeral_eq_natCast]
  | packed a b ha hb =>
    simp [graph, modelEval, ha, hb, I0451.Arithmetization.cantor_defined.iff, BinderNotation.finSuccItr]
  | tagged tag a b ha hb =>
    simp [graph, modelEval, ha, hb, tagDef_eval, BinderNotation.finSuccItr]

theorem graphOn_eval {n : Nat} (value : Value) (slots : Fin 10 → Fin n) (v : Fin n → V) :
    (graphOn value slots).val.Evalb v ↔ v (slots 0) = modelEval (fun i => v (slots i.succ)) value := by
  simpa only [graphOn, Bounding.HierarchySymbol.Semiformula.val_rew, Semiformula.eval_substs,
    Semiterm.val_bvar, Function.comp_def] using graph_eval value (fun i => v (slots i))

theorem eval_closed (e : Value) (closed : e.closed = true) (s : Fin 9 → V) :
    modelEval s e = (e.eval (fun _ => 0) : V) := by
  induction e with
  | input i => simp [SymbolicFormula.Value.closed] at closed
  | number n => rfl
  | packed a b left right | tagged _ a b left right =>
    obtain ⟨aClosed, bClosed⟩ := Bool.and_eq_true_iff.mp closed
    simp [modelEval, modelTag, SymbolicFormula.Value.eval, NativeFormula.tagged,
      left aClosed, right bClosed, Nat.cast_add, Nat.cast_mul, cantor_cast]

end ArithmeticValue

theorem ArithmeticValue.eval_heads (r : Fin 9 → V) (a b c x : Value) :
    ((NativeHilbert.template expressionCodes).heads a b c x).map (modelEval r) =
      (NativeHilbert.template modelCodes).heads (modelEval r a) (modelEval r b) (modelEval r c) (modelEval r x) := by
  simp only [NativeHilbert.template, I0451.Logic.AxiomEncoding.heads, expressionCodes, modelCodes,
    Codes.ex, Codes.neg, List.map_cons, List.map_nil, modelEval, Nat.cast_one]

theorem ArithmeticValue.eval_bundle (r : Fin 9 → V) (a b c : Value) :
    modelEval r ((NativeHilbert.template expressionCodes).bundle a b c) =
      (NativeHilbert.template modelCodes).bundle (modelEval r a) (modelEval r b) (modelEval r c) := by
  simp only [NativeHilbert.template, I0451.Logic.AxiomEncoding.bundle, I0451.Logic.AxiomEncoding.containerCode,
    I0451.Logic.AxiomEncoding.collectionCode, I0451.Logic.AxiomEncoding.extensionalityCode,
    I0451.Logic.AxiomEncoding.subset, expressionCodes, modelCodes, Codes.ex, Codes.and, Codes.neg, modelEval, Nat.cast_one]

theorem choiceDef_eval (out : V) : (closedGraph choiceTerm).val.Evalb ![out] ↔ out = (ExtraOutput.choiceCode : V) := by
  rw [closedGraph, ArithmeticValue.graphOn_eval,
    ArithmeticValue.eval_closed _ ExtraOutput.choice_word_closed] <;> rfl

theorem rankDef_eval (out : V) : (closedGraph rankTerm).val.Evalb ![out] ↔ out = (ExtraOutput.rankCode : V) := by
  rw [closedGraph, ArithmeticValue.graphOn_eval,
    ArithmeticValue.eval_closed _ ExtraOutput.rank_word_closed] <;> rfl

private theorem headGraphs_eval (exprs : List Value) (v : Fin 5 → V) :
    (headGraphs exprs).val.Evalb v ↔
      ∃ expr ∈ exprs, v 0 = ArithmeticValue.modelEval (fun i => v (headSlots i.succ)) expr := by
  induction exprs with
  | nil => simp [headGraphs]
  | cons expr rest ih =>
    have shape : (headGraphs (expr :: rest)).val = (ArithmeticValue.graphOn expr headSlots).val ⋎ (headGraphs rest).val := rfl
    simp only [shape, LogicalConnective.HomClass.map_or, ArithmeticValue.graphOn_eval,
      ih, List.mem_cons, exists_eq_or_imp, show headSlots 0 = 0 from rfl]
    rfl

theorem headsDef_eval (f a b c x : V) :
    headsDef.val.Evalb ![f, a, b, c, x] ↔ f ∈ (NativeHilbert.template modelCodes).heads a b c x := by
  let v : Fin 5 → V := ![f, a, b, c, x]
  let evaluate := ArithmeticValue.modelEval (fun i => v (headSlots i.succ))
  let expressions := (NativeHilbert.template expressionCodes).heads (.input 0) (.input 1) (.input 2) (.input 3)
  have same : expressions.map evaluate = (NativeHilbert.template modelCodes).heads a b c x :=
    ArithmeticValue.eval_heads _ (.input 0) (.input 1) (.input 2) (.input 3)
  change (headGraphs expressions).val.Evalb v ↔ _
  rw [headGraphs_eval, ← same]
  exact ⟨fun ⟨e, found, eq⟩ => List.mem_map.mpr ⟨e, found, eq.symm⟩,
    fun h => by obtain ⟨e, found, eq⟩ := List.mem_map.mp h; exact ⟨e, found, eq.symm⟩⟩

theorem bundleDef_eval (f a b c : V) :
    bundleDef.val.Evalb ![f, a, b, c] ↔ f = (NativeHilbert.template modelCodes).bundle a b c := by
  rw [bundleDef, ArithmeticValue.graphOn_eval, ArithmeticValue.eval_bundle] <;> rfl

inductive Line (book : V) (line : V) : V → Prop where
  | truth : Line book line 0
  | choice : Line book line (ExtraOutput.choiceCode : V)
  | rank : Line book line (ExtraOutput.rankCode : V)
  | head (a b c x f : V) (member : f ∈ (NativeHilbert.template modelCodes).heads a b c x) : Line book line f
  | bundle (a b c : V) (left : c ≠ a) (right : c ≠ b) : Line book line ((NativeHilbert.template modelCodes).bundle a b c)
  | generalize (label prior : V) (earlier : prior < line) : Line book line (modelTag 2 label (znth book prior))
  | detach (a b i j : V) (first : i < line) (second : j < line)
      (antecedent : znth book i = a) (conditional : znth book j = modelTag 0 a b) : Line book line b

def ProofBook (book f : V) : Prop :=
  Seq book ∧ (∃ i < lh book, znth book i = f) ∧ ∀ i < lh book, Line book i (znth book i)

def Derivable (f : V) : Prop := ∃ book, ProofBook book f

theorem numeral_operator (v : Fin 0 → V) (n : Nat) :
    (Semiterm.Operator.numeral ℒₒᵣ n).val v = (n : V) := by
  rw [show v = (![] : Fin 0 → V) from Subsingleton.elim _ _,
    Tarski.Structure.numeral_eq_numeral, numeral_eq_natCast]

attribute [local irreducible] ExtraOutput.choiceCode ExtraOutput.rankCode
attribute [local simp] numeral_operator

theorem lineDef_eval (f book line : V) : lineDef.val.Evalb ![f, book, line] ↔ Line book line f := by
  have choice (f : V) : (closedGraph choiceTerm).val.Eval (fun _ : Fin 1 => f) Empty.elim ↔ f = (ExtraOutput.choiceCode : V) := by
    simpa only [Matrix.vec_single_eq_const] using choiceDef_eval f
  have rank (f : V) : (closedGraph rankTerm).val.Eval (fun _ : Fin 1 => f) Empty.elim ↔ f = (ExtraOutput.rankCode : V) := by
    simpa only [Matrix.vec_single_eq_const] using rankDef_eval f
  have heads (f a b c x : V) : headsDef.val.Eval (f :> a :> b :> c :> fun _ : Fin 1 => x) Empty.elim ↔
      f ∈ (NativeHilbert.template modelCodes).heads a b c x := by
    simpa only [Matrix.vec_single_eq_const] using headsDef_eval f a b c x
  have bundle (f a b c : V) : bundleDef.val.Eval (f :> a :> b :> fun _ : Fin 1 => c) Empty.elim ↔
      f = (NativeHilbert.template modelCodes).bundle a b c := by
    simpa only [Matrix.vec_single_eq_const] using bundleDef_eval f a b c
  have tag (k : Nat) (f a b : V) : (tagDef k).val.Eval (f :> a :> fun _ : Fin 1 => b) Empty.elim ↔
      f = modelTag k a b := by
    simpa only [Matrix.vec_single_eq_const] using tagDef_eval k f a b
  simp [lineDef, choice, rank, heads, bundle, tag, znth_defined.iff,
    Matrix.comp_vecCons', Function.comp_def]
  constructor
  · rintro (zero | choiceCode | rankCode | ⟨a, b, c, x, member⟩ | ⟨a, b, c, fa, fb, rfl⟩ |
      ⟨label, prior, before, rfl⟩ | ⟨i, hi, j, hj, conditional⟩)
    · exact zero.symm ▸ Line.truth
    · exact choiceCode.symm ▸ Line.choice
    · exact rankCode.symm ▸ Line.rank
    · exact .head a b c x f member
    · exact .bundle a b c fa fb
    · exact .generalize label prior before
    · exact .detach _ _ i j hi hj rfl conditional
  · intro proof
    cases proof with
    | truth => exact .inl rfl
    | choice => exact .inr (.inl rfl)
    | rank => exact .inr (.inr (.inl rfl))
    | head a b c x f member => exact .inr (.inr (.inr (.inl ⟨a, b, c, x, member⟩)))
    | bundle a b c fa fb => exact .inr (.inr (.inr (.inr (.inl ⟨a, b, c, fa, fb, rfl⟩))))
    | generalize label prior before => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨label, prior, before, rfl⟩)))))
    | detach a b i j hi hj first second =>
      exact .inr (.inr (.inr (.inr (.inr (.inr ⟨i, hi, j, hj, by rw [first, second]⟩)))))

theorem derivesDef_eval (f : V) : derivesDef.val.Evalb ![f] ↔ Derivable f := by
  have read (f book line : V) : lineDef.val.Eval (f :> book :> fun _ : Fin 1 => line) Empty.elim ↔ Line book line f := by
    simpa only [Matrix.vec_single_eq_const] using lineDef_eval f book line
  simp [derivesDef, Derivable, ProofBook, lh_defined.iff, znth_defined.iff, read,
    Matrix.comp_vecCons', Function.comp_def, eq_comm]

theorem refutable_eval : refutable.val.Evalb (![] : Fin 0 → V) ↔ Derivable (1 : V) := by
  simpa [refutable, Semiformula.eval_substs, Function.comp_def, Matrix.vec_single_eq_const]
    using derivesDef_eval (1 : V)

end PalomarI0469.ArithmeticDerivation
