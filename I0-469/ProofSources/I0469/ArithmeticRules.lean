module
public import I0469.ArithmeticDerivation
public import Foundation.FirstOrder.Arithmetic.Basic.Model

@[expose] public section
namespace PalomarI0469.ArithmeticDerivation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization (AppendedPrefix appendedSequence_exists cantor_zero znth_append_last znth_append_old)
open ZF207.CKernel.Generic (Logic)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! The internal proof books use Foundation's coded sequences. The
book concatenation proof follows `I0451.ArithmeticNativeRules`. -/

private theorem Line.transfer {before after i j f : V} (step : Line before i f)
    (index : V → V) (earlier : ∀ k < i, index k < j)
    (agrees : ∀ k < i, znth after (index k) = znth before k) : Line after j f := by
  cases step with
  | truth => exact .truth
  | choice => exact .choice
  | rank => exact .rank
  | head a b c x f member => exact .head a b c x f member
  | bundle a b c ha hb => exact .bundle a b c ha hb
  | generalize label k hk =>
    simpa only [agrees k hk] using (Line.generalize (book := after) label _ (earlier k hk))
  | detach a b k l hk hl antecedent conditional =>
    exact .detach a f (index k) (index l) (earlier k hk) (earlier l hl)
      ((agrees k hk).trans antecedent) ((agrees l hl).trans conditional)

private theorem ProofBook.append {book f g : V} (old : ProofBook book f) (last : Line book (lh book) g) :
    ProofBook (book ⁀' g) g := by
  obtain ⟨seq, _, lines⟩ := old
  refine ⟨seq.seqCons _, ⟨lh book, by simp [seq], znth_append_last seq g⟩, ?_⟩
  intro i inside
  rw [seq.lh_seqCons] at inside
  rcases eq_or_lt_of_le (lt_succ_iff_le.mp inside) with rfl | earlier
  · rw [znth_append_last seq g]
    exact last.transfer id (fun _ h => h) (fun _ h => znth_append_old seq _ h)
  · rw [znth_append_old seq g earlier]
    exact (lines i earlier).transfer id (fun _ h => h) (fun _ h => znth_append_old seq _ (lt_trans h earlier))

theorem Derivable.single {f : V} (first : Line (∅ : V) 0 f) : Derivable f := by
  have seq : Seq (∅ : V) := by simp
  refine ⟨(∅ : V) ⁀' f, seq.seqCons f, ⟨0, by simp [seq], by simpa using znth_append_last seq f⟩, ?_⟩
  intro i inside
  rw [seq.lh_seqCons, lh_empty, zero_add] at inside
  have eq : i = 0 := by simpa using inside
  subst i
  rw [show znth ((∅ : V) ⁀' f) 0 = f by simpa using znth_append_last seq f]
  exact first.transfer id (fun _ h => (not_lt_zero h).elim) (fun _ h => (not_lt_zero h).elim)

private theorem books_append {left right joined a b : V} (concat : AppendedPrefix left right (lh right) joined)
    (l : ProofBook left a) (r : ProofBook right b) :
    ProofBook joined a ∧ ∃ i < lh joined, znth joined i = b := by
  obtain ⟨_, ⟨i, hi, hasA⟩, leftLines⟩ := l
  obtain ⟨_, ⟨j, hj, hasB⟩, rightLines⟩ := r
  have inLeft (k : V) (hk : k < lh left) : k < lh joined := by
    rw [concat.length]
    exact lt_of_lt_of_le hk (by simp)
  have inRight (k : V) (hk : k < lh right) : lh left + k < lh joined := by
    rw [concat.length, add_comm (lh left) k, add_comm (lh left) (lh right)]
    exact add_lt_add_left hk _
  refine ⟨⟨concat.sequence, ⟨i, inLeft i hi, (concat.first i hi).trans hasA⟩, ?_⟩,
    ⟨lh left + j, inRight j hj, (concat.last j hj).trans hasB⟩⟩
  intro k inside
  by_cases first : k < lh left
  · rw [concat.first k first]
    exact (leftLines k first).transfer id (fun _ h => h) (fun n h => concat.first n (lt_trans h first))
  · have beyond : lh left ≤ k := le_of_not_gt first
    let offset := k - lh left
    have position : k = lh left + offset := by rw [add_comm, tsub_add_cancel_of_le beyond]
    have inRight : offset < lh right := by
      rw [position, concat.length, add_comm (lh left) offset, add_comm (lh left) (lh right)] at inside
      exact lt_of_add_lt_add_right inside
    rw [position, concat.last _ inRight]
    exact (rightLines offset inRight).transfer (lh left + ·)
      (fun n h => by simpa [add_comm (lh left)] using add_lt_add_left h (lh left))
      (fun n h => concat.last n (lt_trans h inRight))

theorem Derivable.generalize (label : V) {f : V} (proof : Derivable f) : Derivable (modelTag 2 label f) := by
  obtain ⟨book, proof⟩ := proof
  obtain ⟨i, hi, atI⟩ := proof.2.1
  exact ⟨_, proof.append (atI ▸ Line.generalize label i hi)⟩

theorem Derivable.detach {a b : V} (premise : Derivable a) (implication : Derivable (modelTag 0 a b)) : Derivable b := by
  obtain ⟨left, premise⟩ := premise
  obtain ⟨right, implication⟩ := implication
  obtain ⟨joined, concat⟩ := appendedSequence_exists premise.1 right
  obtain ⟨together, j, hj, rightAt⟩ := books_append concat premise implication
  obtain ⟨i, hi, leftAt⟩ := together.2.1
  exact ⟨_, together.append (.detach a b i j hi hj leftAt rightAt)⟩

noncomputable def modelRules : NativeHilbert.Rules (modelCodes (V := V)) where
  Prov := Derivable
  implies := Derivable.detach
  generalize := Derivable.generalize
  head {a b c x f} h := Derivable.single (.head a b c x f h)
  bundle {a b c} ha hb := Derivable.single (.bundle a b c ha hb)

/-- The exact literal rules derive irreflexivity at any nonzero label.
Equality with a witness at label zero reduces self-membership to the
literal contradiction code. -/
theorem derives_irreflexivity (x : V) (nonzero : (0 : V) ≠ x) :
    Derivable ((modelCodes (V := V)).neg ((modelCodes (V := V)).mem x x)) := by
  let rules := modelRules (V := V)
  let L := rules.hilbert
  let self := L.mem x x
  let same := L.eq x 0
  have left : L.Prov (L.imp same (L.imp self (L.mem 0 x))) :=
    rules.head (a := 0) (b := x) (c := x) (x := 0) (by
      simp [self, same, L, rules, NativeHilbert.Rules.hilbert, NativeHilbert.template, I0451.Logic.AxiomEncoding.heads])
  have right : L.Prov (L.imp same (L.imp (L.mem 0 x) L.bot)) := by
    have rule : L.Prov (L.imp same (L.imp (L.mem 0 x) (L.mem 0 0))) :=
      rules.head (a := x) (b := 0) (c := 0) (x := 0) (by
        simp [same, L, rules, NativeHilbert.Rules.hilbert, NativeHilbert.template, I0451.Logic.AxiomEncoding.heads])
    have bottom : L.mem 0 0 = L.bot := by
      change modelTag 1 (0 : V) 0 = 1
      simp [modelTag, cantor_zero]
    exact bottom ▸ rule
  have equality : L.Ctx [same, self] same := .head
  have fact : L.Ctx [same, self] self := .hyp (by simp)
  have failure : L.Ctx [same, self] L.bot := .mp (.mp fact (.mp equality (.thm left))) (.mp equality (.thm right))
  have all : L.Ctx [self] (L.all 0 (L.imp same L.bot)) := failure.deduction.generalize 0 (by
    intro p included
    have eq : p = self := by simpa using included
    subst p
    exact rules.vac_mem nonzero nonzero)
  have someEqual : L.Prov (L.ex 0 same) := L.mp (rules.eq_witness 0 x)
    (L.existsMono 0 (rules.eq_symm (fun a => ⟨a + 1, (lt_add_one a).ne'⟩) 0 x))
  exact (Logic.Ctx.existsElim 0 (L.botVacuity 0) all (.thm someEqual)).deduction.empty

/-- Induction through a model's proof book, including nonstandard book
lengths. The interpretation only needs the displayed native rules. -/
theorem Derivable.interpret [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {f : V} (proof : Derivable f)
    (rules : NativeHilbert.Rules (modelCodes (V := V))) (defined : 𝚺ᴬ_[3]-Predicate[V] rules.Prov)
    (truth : rules.Prov 0) (choice : rules.Prov (ExtraOutput.choiceCode : V))
    (rank : rules.Prov (ExtraOutput.rankCode : V)) : rules.Prov f := by
  obtain ⟨book, _, ⟨line, inBook, rfl⟩, checked⟩ := proof
  have formula : 𝚺ᴬ_[3]-Predicate[V] (fun i => i < lh book → rules.Prov (znth book i)) := by
    definability
  have each := InductionOnHierarchy.order_induction 𝚺 3 formula (by
    intro i previous inside
    have before (j : V) (earlier : j < i) : rules.Prov (znth book j) :=
      previous j earlier (lt_trans earlier inside)
    have law := checked i inside
    generalize observed : znth book i = value at law ⊢
    cases law with
    | truth => exact truth
    | choice => exact choice
    | rank => exact rank
    | head a b c x f member => exact rules.head member
    | bundle a b c first second => exact rules.bundle first second
    | generalize label prior earlier => exact rules.generalize label (before prior earlier)
    | detach a b l r hl hr premise implication =>
      have conditional := before r hr
      rw [implication] at conditional
      exact rules.implies (premise ▸ before l hl) conditional)
  exact each line inBook

theorem modelTag_nat (tag a b : Nat) : modelTag tag a b = NativeFormula.tagged tag a b := by
  simp [modelTag, NativeFormula.tagged, I0451.Arithmetization.cantor_nat_pair]

private theorem modelCodes_nat : (modelCodes (V := Nat)) = NativeHilbert.nativeCodes := by
  have operators (tag : Nat) : modelTag (V := Nat) tag = NativeFormula.tagged tag := by
    funext a b
    exact modelTag_nat tag a b
  unfold modelCodes NativeHilbert.nativeCodes
  simp only [operators]
  rfl

private theorem template_nat : NativeHilbert.template (modelCodes (V := Nat)) = AXOutput.encoding := by
  rw [modelCodes_nat]
  rfl

attribute [local irreducible] ExtraOutput.choiceCode ExtraOutput.rankCode

private theorem Line.sound_nat {book line f : Nat} (step : Line book line f)
    (previous : ∀ i < line, ProofWords.Derives (znth book i)) : ProofWords.Derives f := by
  cases step with
  | truth => exact .truth
  | choice => simpa only [natCast_nat] using ProofWords.Derives.choice
  | rank => simpa only [natCast_nat] using ProofWords.Derives.rank
  | head a b c x f member => exact .head a b c x f (by simpa [template_nat] using member)
  | bundle a b c ha hb =>
    simpa only [template_nat] using ProofWords.Derives.bundle a b c ha hb
  | generalize label prior earlier =>
    exact (modelTag_nat 2 label (znth book prior)).symm ▸ ProofWords.Derives.gen label _ (previous prior earlier)
  | detach a b i j hi hj first second =>
    have conditional := previous j hj
    rw [second, modelTag_nat] at conditional
    exact .mp (first ▸ previous i hi) conditional

theorem derives_nat (f : Nat) : Derivable f ↔ ProofWords.Derives f := by
  constructor
  · rintro ⟨book, _, ⟨i, hi, rfl⟩, lines⟩
    have valid (line : Nat) (inside : line < lh book) : ProofWords.Derives (znth book line) := by
      induction line using Nat.strongRecOn with
      | ind line ih =>
        exact (lines line inside).sound_nat fun j earlier => ih j earlier (lt_trans earlier inside)
    exact valid i hi
  · intro proof
    induction proof with
    | truth => exact Derivable.single .truth
    | choice => simpa only [natCast_nat] using (Derivable.single (V := Nat) .choice)
    | rank => simpa only [natCast_nat] using (Derivable.single (V := Nat) .rank)
    | head a b c x f h => exact Derivable.single (.head a b c x f (template_nat.symm ▸ h))
    | bundle a b c ha hb =>
      simpa only [template_nat] using (Derivable.single (V := Nat) (.bundle a b c ha hb))
    | gen label a _ ih =>
      simpa only [modelTag_nat, NativeFormula.all] using ih.generalize label
    | @mp a b _ _ left right =>
      exact left.detach (by simpa only [modelTag_nat, NativeFormula.imp] using right)

theorem refutable_nat : refutable.val.Evalb (![] : Fin 0 → Nat) ↔ ProofWords.Derives 1 :=
  refutable_eval.trans (derives_nat 1)

end PalomarI0469.ArithmeticDerivation
