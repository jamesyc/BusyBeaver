module
public import I0469.ProgramInterpreter

@[expose] public section
namespace PalomarI0469.NativeControl
open PalomarI0469.Runtime Decoder

abbrev Registers := Fin 9 → Nat
abbrev Site := List Bool

def bits (word : String) : Site := word.toList.map (· == '1')

def atSite (stem : Site) (suffix : String) : Site := stem ++ bits suffix

def write (r : Registers) (i : Fin 9) (v : Nat) : Registers :=
  fun j => if j = i then v else r j

@[simp] theorem write_at (r : Registers) (i : Fin 9) (v : Nat) : write r i v i = v := by
  simp [write]

@[simp] theorem write_else (r : Registers) {i j : Fin 9} (v : Nat) (distinct : j ≠ i) :
    write r i v j = r j := by simp [write, distinct]

@[simp] theorem write_same (r : Registers) (i : Fin 9) : write r i (r i) = r := by
  funext j
  by_cases h : j = i <;> simp [write, h]

@[simp] theorem write_twice (r : Registers) (i : Fin 9) (a b : Nat) :
    write (write r i a) i b = write r i b := by
  funext j
  by_cases h : j = i <;> simp [write, h]

theorem write_comm (r : Registers) {i j : Fin 9} (distinct : i ≠ j) (a b : Nat) :
    write (write r i a) j b = write (write r j b) i a := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [distinct]
  · simp [write, hi]

/-- The nine live registers are packed in decreasing rank after the reserve. -/
def bank (reserve : List Nat) (r : Registers) : List Nat :=
  reserve ++ List.ofFn fun i : Fin 9 => r i.rev

def Matches (reserve : List Nat) (s : ProgramState) (site : Site) (r : Registers) : Prop :=
  tapeCode s.address = tapeCode site ∧ s.bank = bank reserve r

private theorem ofFn_write (r : Registers) (i : Fin 9) (v : Nat) :
    (List.ofFn fun j : Fin 9 => write r i v j.rev) =
      (List.ofFn fun j : Fin 9 => r j.rev).set i.rev.val v := by
  apply List.ext_getElem (by simp)
  intro j hl hr
  rw [List.getElem_ofFn, List.getElem_set, List.getElem_ofFn]
  have test : ((⟨j, by simpa using hl⟩ : Fin 9).rev = i) ↔ i.rev.val = j := by
    constructor
    · intro h
      have eq := congrArg Fin.rev h
      simpa using congrArg Fin.val eq.symm
    · intro h
      have eq : i.rev = ⟨j, by simpa using hl⟩ := Fin.ext h
      simpa using congrArg Fin.rev eq.symm
  simp only [write, test]

private theorem arithmetic_at {reserve : List Nat} {r : Registers} {s : ProgramState}
    {word : Site} (m : Matches reserve s word r) (nonempty : reserve ≠ [])
    (op : RegisterOp) (i : Fin 9)
    (row : decodeInstruction 118 root (tapeCode word) = some (word, issueControl op i, 0)) :
    execute s = match op, r i with
      | .inc, v => some (some
          (⟨(addressCarry word.reverse).reverse, bank reserve (write r i (v + 1))⟩, 0))
      | .dec, v + 1 => some (some
          (⟨(addressCarry word.reverse).reverse, bank reserve (write r i v)⟩, 1))
      | .dec, 0 => (stripMarked false word.reverse 1).map fun rest =>
          some (⟨(addressCarry rest).reverse, bank reserve r⟩, word.length - rest.length + 1) := by
  let live := List.ofFn fun j : Fin 9 => r j.rev
  let k := i.rev.val
  have length : live.length = 9 := List.length_ofFn
  have index : k < live.length := length ▸ i.rev.isLt
  have slot : live[k] = r i := by
    change (List.ofFn fun j : Fin 9 => r j.rev)[i.rev.val] = r i
    rw [List.getElem_ofFn]
    exact congrArg r (Fin.rev_rev i)
  let before := reserve ++ live.take k
  let after := live.drop (k + 1)
  have split : bank reserve r = before ++ r i :: after := by
    have h := List.take_append_drop k live
    rw [List.drop_eq_getElem_cons index, slot] at h
    change reserve ++ live = (reserve ++ live.take k) ++ r i :: live.drop (k + 1)
    rw [List.append_assoc, h]
  have updated (v : Nat) : bank reserve (write r i v) = before ++ v :: after := by
    change reserve ++ (List.ofFn fun j : Fin 9 => write r i v j.rev) =
      (reserve ++ live.take k) ++ v :: live.drop (k + 1)
    rw [ofFn_write, List.append_assoc]
    change reserve ++ live.set k v = _
    simp only [List.set_eq_take_append_cons_drop, index, ite_true]
  have rank : after.length = i.val := by
    have bound := i.isLt
    simp only [after, List.length_drop, length, k, Fin.val_rev]
    omega
  have padded : before ≠ [] := by simp [before, nonempty]
  have h : execute s = arithmeticEffect word (bank reserve r) op i := by
    simpa [execute, m.1, m.2, row] using execute_at_issue word (bank reserve r) op i
  rw [h, split, arithmetic_on_split _ _ _ _ _ _ rank padded]
  cases op <;> cases r i <;> simp only [updated]

/-- Finite exact execution between two named instruction boundaries. The
concrete state can represent its address with any number of trailing zeros. -/
def Advances (reserve : List Nat) (a : Site) (r : Registers) (b : Site) (r' : Registers) : Prop :=
  ∀ s, Matches reserve s a r →
    ∃ n t, runProgram n s = some t ∧ Matches reserve t b r'

theorem Advances.refl (reserve : List Nat) (a : Site) (r : Registers) : Advances reserve a r a r :=
  fun s m => ⟨0, s, rfl, m⟩

theorem run_append {n m : Nat} {s t u : ProgramState}
    (first : runProgram n s = some t) (second : runProgram m t = some u) :
    runProgram (n + m) s = some u := by
  simpa only [runProgram_add, first, Option.bind_some] using second

theorem Advances.trans {reserve : List Nat} {a b c : Site} {r s t : Registers}
    (ab : Advances reserve a r b s) (bc : Advances reserve b s c t) : Advances reserve a r c t := by
  intro source input
  obtain ⟨n, middle, first, atMiddle⟩ := ab source input
  obtain ⟨m, target, second, atTarget⟩ := bc middle atMiddle
  exact ⟨n + m, target, run_append first second, atTarget⟩

private theorem Advances.one {reserve : List Nat} {a b : Site} {r r' : Registers}
    (step : ∀ s, Matches reserve s a r → ∃ t growth,
      execute s = some (some (t, growth)) ∧ Matches reserve t b r') : Advances reserve a r b r' := by
  intro s input
  obtain ⟨t, growth, h, result⟩ := step s input
  exact ⟨1, t, by simp [runProgram, h], result⟩

def Increment (site next : Site) (i : Fin 9) : Prop :=
  decodeInstruction 118 root (tapeCode site) = some (site, issueControl .inc i, 0) ∧
  tapeCode (addressCarry site.reverse).reverse = tapeCode next

def Decrement (site positive zero : Site) (i : Fin 9) : Prop :=
  decodeInstruction 118 root (tapeCode site) = some (site, issueControl .dec i, 0) ∧
  tapeCode (addressCarry site.reverse).reverse = tapeCode positive ∧
  ((stripMarked false site.reverse 1).map fun rest => tapeCode (addressCarry rest).reverse) =
    some (tapeCode zero)

def Jump (site next : Site) (port : Nat) : Prop :=
  decodeInstruction 118 root (tapeCode site) = some (site, port, 0) ∧
  purePort port = true ∧ port ≠ workingStates ∧
  ((pureUpdate port site).map fun out => tapeCode out.1) = some (tapeCode next)

instance (a b : Site) (i : Fin 9) : Decidable (Increment a b i) := by
  unfold Increment
  infer_instance

instance (a b c : Site) (i : Fin 9) : Decidable (Decrement a b c i) := by
  unfold Decrement
  infer_instance

instance (a b : Site) (port : Nat) : Decidable (Jump a b port) := by
  unfold Jump
  infer_instance

theorem Increment.run {a b : Site} {i : Fin 9} (row : Increment a b i)
    {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers) :
    Advances reserve a r b (write r i (r i + 1)) := by
  apply Advances.one
  intro s m
  exact ⟨_, 0, arithmetic_at m nonempty .inc i row.1, row.2, rfl⟩

inductive IncRun (register : Fin 9) : Site → Site → Nat → Prop where
  | done (site : Site) : IncRun register site site 0
  | step {a b c : Site} {n : Nat} :
      Increment a b register → IncRun register b c n → IncRun register a c (n + 1)

theorem IncRun.run {a b : Site} {i : Fin 9} {n : Nat} (rows : IncRun i a b n)
    {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers) :
    Advances reserve a r b (write r i (r i + n)) := by
  induction rows generalizing r with
  | done site => simpa using Advances.refl reserve site r
  | step row rest ih =>
    have steps := (row.run nonempty r).trans (ih (write r i (r i + 1)))
    simpa [Nat.add_assoc, Nat.add_comm 1] using steps

theorem Decrement.run_pos {a b c : Site} {i : Fin 9} (row : Decrement a b c i)
    {reserve : List Nat} (nonempty : reserve ≠ []) {r : Registers} {v : Nat}
    (pos : r i = v + 1) : Advances reserve a r b (write r i v) := by
  apply Advances.one
  intro s m
  have execution := arithmetic_at m nonempty .dec i row.1
  rw [pos] at execution
  exact ⟨_, 1, execution, row.2.1, rfl⟩

theorem Decrement.run_zero {a b c : Site} {i : Fin 9} (row : Decrement a b c i)
    {reserve : List Nat} (nonempty : reserve ≠ []) {r : Registers}
    (zero : r i = 0) : Advances reserve a r c r := by
  apply Advances.one
  intro s m
  have execution := arithmetic_at m nonempty .dec i row.1
  have exit := row.2.2
  cases rest : stripMarked false a.reverse 1 with
  | none => simp [rest] at exit
  | some bits =>
    simp only [zero, rest, Option.map_some] at execution
    exact ⟨_, _, execution, Option.some.inj (by simpa only [rest, Option.map_some] using exit), rfl⟩

theorem Jump.run {a b : Site} {port : Nat} (row : Jump a b port)
    (reserve : List Nat) (r : Registers) : Advances reserve a r b r := by
  apply Advances.one
  intro s m
  obtain ⟨decoded, pure, regular, target⟩ := row
  cases result : pureUpdate port a with
  | none => simp [result] at target
  | some p =>
    obtain ⟨address, growth⟩ := p
    refine ⟨⟨address, bank reserve r⟩, growth, ?_, ?_, rfl⟩
    · simp [execute, m.1, m.2, decoded, executeEffect, pure, regular, result]
    · simpa [result] using target

def addScaled (r δ : Registers) (n : Nat) : Registers := fun i => r i + n * δ i

/-- A batch of increments that does not write its loop counter can be
repeated once per unit of that counter. -/
theorem accumulate {entry body exit : Site} {src : Fin 9} {δ : Registers}
    (test : Decrement entry body exit src) (unchanged : δ src = 0)
    {reserve : List Nat} (nonempty : reserve ≠ [])
    (loop : ∀ r, Advances reserve body r entry (addScaled r δ 1)) (r : Registers) :
    Advances reserve entry r exit (write (addScaled r δ (r src)) src 0) := by
  generalize count : r src = n
  induction n generalizing r with
  | zero =>
    have same : addScaled r δ 0 = r := by funext i; simp [addScaled]
    have keep : write r src 0 = r := by simpa only [count] using write_same r src
    simpa only [same, keep] using test.run_zero nonempty count
  | succ n ih =>
    let spent := write r src n
    let next := addScaled spent δ 1
    have remaining : next src = n := by simp [next, spent, addScaled, unchanged]
    have equal : write (addScaled next δ n) src 0 = write (addScaled r δ (n + 1)) src 0 := by
      funext i
      by_cases atSource : i = src
      · simp [write, atSource]
      · simp [addScaled, next, spent, atSource, Nat.succ_mul, Nat.add_assoc, Nat.add_comm (δ i)]
    rw [← equal]
    exact (test.run_pos nonempty count).trans ((loop spent).trans (ih next remaining))

/-- A loop which consumes a counter and adds its value to a distinct counter. -/
structure Transfer (entry exit : Site) (src dst : Fin 9) : Prop where
  rows : ∃ credit back port, Decrement entry credit exit src ∧
    Increment credit back dst ∧ Jump back entry port

def transfer (src dst : Fin 9) (r : Registers) : Registers :=
  write (write r src 0) dst (r dst + r src)

theorem Transfer.run {entry exit : Site} {src dst : Fin 9} (loop : Transfer entry exit src dst)
    (distinct : src ≠ dst) {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers) :
    Advances reserve entry r exit (transfer src dst r) := by
  obtain ⟨credit, back, port, test, inc, jump⟩ := loop.rows
  let δ : Registers := fun i => if i = dst then 1 else 0
  have body (s : Registers) : Advances reserve credit s entry (addScaled s δ 1) := by
    have same : write s dst (s dst + 1) = addScaled s δ 1 := by
      funext i
      by_cases h : i = dst <;> simp [write, addScaled, δ, h]
    rw [← same]
    exact (inc.run nonempty s).trans (jump.run reserve _)
  have result : write (addScaled r δ (r src)) src 0 = transfer src dst r := by
    funext i
    by_cases h : i = dst <;> by_cases k : i = src <;>
      simp_all [write, addScaled, transfer, δ]
  simpa only [result] using accumulate test (by simp [δ, distinct]) nonempty body r

/-- A destructive transfer that adds the source value to two destinations. -/
structure Duplicate (entry exit : Site) (src a b : Fin 9) : Prop where
  rows : ∃ first second back port, Decrement entry first exit src ∧
    Increment first second a ∧ Increment second back b ∧ Jump back entry port

def duplicate (src a b : Fin 9) (r : Registers) : Registers :=
  write (write (write r src 0) a (r a + r src)) b (r b + r src)

theorem Duplicate.run {entry exit : Site} {src a b : Fin 9} (layout : Duplicate entry exit src a b)
    (sa : src ≠ a) (sb : src ≠ b) (ab : a ≠ b)
    {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers) :
    Advances reserve entry r exit (duplicate src a b r) := by
  obtain ⟨first, second, back, port, test, addA, addB, jump⟩ := layout.rows
  let δ : Registers := fun i => if i = a ∨ i = b then 1 else 0
  have body (s : Registers) : Advances reserve first s entry (addScaled s δ 1) := by
    let raised := write s a (s a + 1)
    have same : write raised b (raised b + 1) = addScaled s δ 1 := by
      funext i
      by_cases h : i = a <;> by_cases k : i = b <;>
        simp_all [write, raised, addScaled, δ, ab.symm]
    rw [← same]
    exact (addA.run nonempty s).trans ((addB.run nonempty raised).trans (jump.run reserve _))
  have result : write (addScaled r δ (r src)) src 0 = duplicate src a b r := by
    funext i
    by_cases h₁ : i = a <;> by_cases h₂ : i = b <;> by_cases hsrc : i = src <;>
      simp_all [write, addScaled, duplicate, δ]
  simpa only [result] using accumulate test (by simp [δ, sa, sb]) nonempty body r

/-- Each positive test advances to the next alternative. A zero test
selects the corresponding branch without changing any counters. -/
inductive Switch (i : Fin 9) : Site → List Site → Site → Prop where
  | done (site : Site) : Switch i site [] site
  | branch {a b c fallback : Site} {rest : List Site} :
      Decrement a b c i → Switch i b rest fallback → Switch i a (c :: rest) fallback

theorem Switch.run {i : Fin 9} {entry fallback : Site} {cases : List Site}
    (rows : Switch i entry cases fallback) {reserve : List Nat} (nonempty : reserve ≠ [])
    (r : Registers) : Advances reserve entry r (cases[r i]?.getD fallback)
      (write r i (r i - cases.length)) := by
  induction rows generalizing r with
  | done site => simpa using Advances.refl reserve site r
  | branch test rest ih =>
    cases count : r i with
    | zero =>
      have same : write r i 0 = r := by simpa only [count] using write_same r i
      simpa [count, same] using test.run_zero nonempty count
    | succ k =>
      have first := test.run_pos nonempty count
      have tail := ih (write r i k)
      simpa [count] using first.trans tail

/-- A destructive decrement loop with no effect on any other register. -/
structure Drain (entry exit : Site) (i : Fin 9) : Prop where
  rows : ∃ back port, Decrement entry back exit i ∧ Jump back entry port

theorem Drain.run {entry exit : Site} {i : Fin 9} (loop : Drain entry exit i)
    {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers) :
    Advances reserve entry r exit (write r i 0) := by
  obtain ⟨back, port, test, jump⟩ := loop.rows
  have empty (s : Registers) (n : Nat) : addScaled s (fun _ => 0) n = s := by
    funext j
    simp [addScaled]
  have body (s : Registers) : Advances reserve back s entry (addScaled s (fun _ => 0) 1) := by
    simpa only [empty] using jump.run reserve s
  simpa only [empty] using accumulate test rfl nonempty body r

end PalomarI0469.NativeControl
