module
public import I0451.Logic.Formula

@[expose] public section
namespace PalomarI0469.NativeFormula
open M6.Source.Cantor

abbrev Formula := I0451.Logic.Formula

/-- The fixed `TR=010` compiler reverses the two arguments when packing
a formula constructor. Candidate words and WFF stack cells keep their order. -/
def tagged (tag lhs rhs : Nat) : Nat := 4 * pair rhs lhs + tag

def imp (lhs rhs : Nat) : Nat := tagged 0 lhs rhs
def mem (lhs rhs : Nat) : Nat := tagged 1 lhs rhs
def all (label body : Nat) : Nat := tagged 2 label body
def equal (lhs rhs : Nat) : Nat := tagged 3 lhs rhs

def negation (p : Nat) : Nat := imp p 1
def existential (label body : Nat) : Nat := negation (all label (negation body))
def conjunction (a b : Nat) : Nat := negation (imp a (negation b))

def code : Formula → Nat
  | .truth => 0
  | .imp lhs rhs => imp (code lhs) (code rhs)
  | .mem lhs rhs => mem lhs rhs
  | .all label body => all label (code body)
  | .equal lhs rhs => equal lhs rhs

/-- The zero alias denotes truth. In every other constructor both decoded
formula operands are smaller than the original code. -/
def decode (n : Nat) : Formula :=
  if _h : n = 0 then .truth
  else
    let xy := M6.Source.Cantor.decode (n / 4)
    match n % 4 with
    | 0 => .imp (decode xy.2) (decode xy.1)
    | 1 => .mem xy.2 xy.1
    | 2 => .all xy.2 (decode xy.1)
    | _ => .equal xy.2 xy.1
termination_by n
decreasing_by
  all_goals
    have bounds := I0451.Logic.decode_bounds (n / 4)
    omega

def Eval {V : Type} (E : V → V → Prop) (values : Nat → V) (n : Nat) : Prop :=
  (decode n).eval E values

private theorem split_tag {tag : Nat} (small : tag < 4) (a b : Nat) :
    M6.Source.Cantor.decode (tagged tag a b / 4) = (b, a) ∧ tagged tag a b % 4 = tag := by
  have div : tagged tag a b / 4 = pair b a := by unfold tagged; omega
  exact ⟨by rw [div, decode_pair], by unfold tagged; omega⟩

theorem eval_zero {V : Type} (E : V → V → Prop) (values : Nat → V) : Eval E values 0 := by
  rw [Eval, decode]
  simp [I0451.Logic.Formula.eval]

theorem eval_imp {V : Type} (E : V → V → Prop) (values : Nat → V) (a b : Nat) :
    Eval E values (imp a b) ↔ (Eval E values a → Eval E values b) := by
  have fields := split_tag (tag := 0) (by decide) a b
  by_cases zero : imp a b = 0
  · have lower := I0451.Logic.pair_ge b a
    unfold imp tagged at zero
    have both : a = 0 ∧ b = 0 := by omega
    obtain ⟨rfl, rfl⟩ := both
    exact ⟨fun _ _ => eval_zero E values, fun _ => eval_zero E values⟩
  · unfold Eval
    rw [decode, dite_eq_right zero]
    simp only [imp, fields.1, fields.2, I0451.Logic.Formula.eval]

theorem eval_mem {V : Type} (E : V → V → Prop) (values : Nat → V) (a b : Nat) :
    Eval E values (mem a b) ↔ E (values a) (values b) := by
  have fields := split_tag (tag := 1) (by decide) a b
  have positive : mem a b ≠ 0 := by unfold mem tagged; omega
  unfold Eval
  rw [decode, dite_eq_right positive]
  simp only [mem, fields.1, fields.2, I0451.Logic.Formula.eval]

theorem eval_all {V : Type} (E : V → V → Prop) (values : Nat → V) (a b : Nat) :
    Eval E values (all a b) ↔ ∀ v, Eval E (I0451.Logic.assign values a v) b := by
  have fields := split_tag (tag := 2) (by decide) a b
  have positive : all a b ≠ 0 := by unfold all tagged; omega
  unfold Eval
  rw [decode, dite_eq_right positive]
  simp only [all, fields.1, fields.2, I0451.Logic.Formula.eval]

theorem eval_equal {V : Type} (E : V → V → Prop) (values : Nat → V) (a b : Nat) :
    Eval E values (equal a b) ↔ values a = values b := by
  have fields := split_tag (tag := 3) (by decide) a b
  have positive : equal a b ≠ 0 := by unfold equal tagged; omega
  unfold Eval
  rw [decode, dite_eq_right positive]
  simp only [equal, fields.1, fields.2, I0451.Logic.Formula.eval]

theorem eval_code {V : Type} (E : V → V → Prop) (values : Nat → V) (f : Formula) :
    Eval E values (code f) ↔ f.eval E values := by
  induction f generalizing values with
  | truth => exact ⟨fun _ => trivial, fun _ => eval_zero E values⟩
  | imp a b left right => simp only [code, I0451.Logic.Formula.eval, eval_imp, left, right]
  | mem a b => exact eval_mem E values a b
  | all a b ih => simp only [code, I0451.Logic.Formula.eval, eval_all, ih]
  | equal a b => exact eval_equal E values a b

theorem refutation_false {V : Type} {E : V → V → Prop} (irrefl : ∀ x, ¬E x x)
    (values : Nat → V) : ¬Eval E values 1 := by
  rw [show (1 : Nat) = mem 0 0 by decide, eval_mem]
  exact irrefl _

theorem eval_negation {V : Type} {E : V → V → Prop} (irrefl : ∀ x, ¬E x x)
    (values : Nat → V) (f : Nat) : Eval E values (negation f) ↔ ¬ Eval E values f := by
  rw [negation, eval_imp]
  exact ⟨fun h hf => refutation_false irrefl values (h hf), fun h hf => (h hf).elim⟩

theorem eval_conjunction {V : Type} {E : V → V → Prop} (irrefl : ∀ x, ¬E x x)
    (values : Nat → V) (a b : Nat) : Eval E values (conjunction a b) ↔ Eval E values a ∧ Eval E values b := by
  classical
  simp [conjunction, eval_negation irrefl, eval_imp, Classical.not_imp]

theorem eval_existential {V : Type} {E : V → V → Prop} (irrefl : ∀ x, ¬E x x)
    (values : Nat → V) (label f : Nat) : Eval E values (existential label f) ↔
      ∃ v, Eval E (I0451.Logic.assign values label v) f := by
  classical
  simp [existential, eval_negation irrefl, eval_all, Classical.not_forall]

theorem decoded_labels (code : Nat) : (decode code).LabelsBelow code := by
  induction code using Nat.strongRecOn with
  | ind code ih =>
    rw [decode]
    split
    · trivial
    · have bounds := I0451.Logic.decode_bounds (code / 4)
      have l : (M6.Source.Cantor.decode (code / 4)).1 < code := by omega
      have r : (M6.Source.Cantor.decode (code / 4)).2 < code := by omega
      split
      · exact ⟨(ih _ r).mono (Nat.le_of_lt r), (ih _ l).mono (Nat.le_of_lt l)⟩
      · exact ⟨r, l⟩
      · exact ⟨r, (ih _ l).mono (Nat.le_of_lt l)⟩
      · exact ⟨r, l⟩

theorem eval_fresh {V : Type} (E : V → V → Prop) (code label : Nat) (enough : code ≤ label)
    (s : Nat → V) (v : V) : Eval E (I0451.Logic.assign s label v) code ↔ Eval E s code :=
  (decode code).eval_fresh E ((decoded_labels code).mono enough) s v

end PalomarI0469.NativeFormula
