module
public import I0469.RegisterTape

@[expose] public section
namespace PalomarI0469.Runtime
open BinaryTape Decoder

def continueZero : Nat := 28
def breakOne : Nat := 15
def continueOne : Nat := 40

def dispatchState (count : Nat) : Nat :=
  ([continueZero, 42, 58, 78, 96, 114, 125, 137] : List Nat)[count]?.getD continueZero

def nextZeroCount (count : Nat) (bit : Bool) : Nat := if bit then 0 else count + 1

/-- A reversed instruction word has no run of eight zeros before its marker. -/
def SafeDispatch : Nat → List Bool → Prop
  | _, [] => True
  | count, bit :: rest =>
    nextZeroCount count bit ≤ 7 ∧ SafeDispatch (nextZeroCount count bit) rest

theorem SafeDispatch.ones {word : List Bool} (safe : SafeDispatch 0 word) (n : Nat) :
    SafeDispatch 0 (List.replicate n true ++ word) := by
  induction n with
  | zero => exact safe
  | succ n ih =>
    rw [List.replicate_succ]
    exact ⟨by decide, ih⟩

/-- Number of zeros beginning at the head of a reversed instruction word. -/
def leadingZeros : List Bool → Nat
  | false :: rest => leadingZeros rest + 1
  | _ => 0

/-- To change the scanner's initial count, only the leading zeros matter. -/
theorem SafeDispatch.recount {word : List Bool} {old count : Nat}
    (safe : SafeDispatch old word) (bound : count + leadingZeros word ≤ 7) :
    SafeDispatch count word := by
  induction word generalizing old count with
  | nil => trivial
  | cons bit rest ih =>
    cases bit with
    | true => exact ⟨show 0 ≤ 7 from by decide, safe.2⟩
    | false =>
      have len : count + (leadingZeros rest + 1) ≤ 7 := bound
      have first : count + 1 ≤ 7 := by omega
      have remaining : count + 1 + leadingZeros rest ≤ 7 := by omega
      exact ⟨first, ih safe.2 remaining⟩

private structure DispatchRows (M : TMN) : Prop where
  onOne : ∀ i : Fin 8, M (dispatchState i.val) true = some (true, false, continueZero)
  onZero : ∀ i : Fin 7,
    M (dispatchState i.val) false = some (false, false, dispatchState (i.val + 1))
  bounce : Window.run M 16 ⟨continueZero, List.replicate 7 false, [false, true]⟩ =
    some ⟨root, true :: List.replicate 8 false, []⟩
  carry : M breakZero false = some (true, false, continueZero)
  carryOne : M breakZero true = some (false, false, breakZero)
  breakSkipTrue : M breakOne true = some (false, false, breakOne)
  breakSkipFalse : M breakOne false = some (false, false, breakZero)
  continueSkipFalse : M continueOne false = some (false, false, continueOne)
  continueSkipTrue : M continueOne true = some (false, false, continueZero)

private theorem dispatch_rows :
    DispatchRows canonicalMachine ∧ DispatchRows unmerged := by
  constructor <;> constructor <;> decide +kernel

private theorem step_before_marker {M : TMN} (rows : DispatchRows M) {count : Nat}
    {bit : Bool} (before : count ≤ 7) (after : nextZeroCount count bit ≤ 7) :
    M (dispatchState count) bit = some (bit, false, dispatchState (nextZeroCount count bit)) := by
  cases bit
  · have bound : count < 7 := by simp [nextZeroCount] at after; omega
    exact rows.onZero ⟨count, bound⟩
  · exact rows.onOne ⟨count, by omega⟩

private theorem scan_word {M : TMN} (rows : DispatchRows M)
    {word : List Bool} {count : Nat} (before : count ≤ 7)
    (safe : SafeDispatch count word) (l r : List Bool) :
    ∃ i : Fin 8, Reach M (zl (dispatchState count) (word ++ l) r)
      (zl (dispatchState i.val) l (word.reverse ++ r)) := by
  induction word generalizing count r with
  | nil => exact ⟨⟨count, by omega⟩, Reach.refl _ _⟩
  | cons bit rest ih =>
    have first := moveLeft (l := rest ++ l) (r := r) (step_before_marker rows before safe.1)
    obtain ⟨i, suffix⟩ := ih safe.1 safe.2 (bit :: r)
    refine ⟨i, ?_⟩
    simpa only [List.cons_append, List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append] using first.trans suffix

private theorem bounce {M : TMN} (rows : DispatchRows M) (r : List Bool) :
    Reach M (zl continueZero [] (true :: r)) (zc root [true] r) := by
  have trace := Window.run_conf rows.bounce [] r
  have zeros : trim (List.replicate 7 false) = [] := by decide +kernel
  have marker : trim (true :: List.replicate 8 false) = [true] := by decide +kernel
  change BinaryTape.run M 16 (zc continueZero (List.replicate 7 false) (false :: true :: r)) =
    some (zc root (true :: List.replicate 8 false) r) at trace
  have single : trim [true] = [true] := by decide +kernel
  exact ⟨16, by simpa only [zc, zl, List.tail_nil, List.headD_nil, trim_nil, zeros, marker, single]
    using trace⟩

private theorem return_root {M : TMN} (rows : DispatchRows M)
    {rev : List Bool} (safe : SafeDispatch 0 rev) (r : List Bool) :
    Reach M (zl continueZero (rev ++ [true]) r) (zc root [true] (rev.reverse ++ r)) := by
  obtain ⟨i, scan⟩ := scan_word rows (by decide) safe [true] r
  have pass := moveLeft (l := []) (r := rev.reverse ++ r) (rows.onOne i)
  exact scan.trans (pass.trans (bounce rows _))

theorem continue_to_root {rev : List Bool} (safe : SafeDispatch 0 rev) (r : List Bool) :
    let input := zl continueZero (rev ++ [true]) r
    let output := zc root [true] (rev.reverse ++ r)
    Reach canonicalMachine input output ∧ Reach unmerged input output :=
  ⟨return_root dispatch_rows.1 safe r, return_root dispatch_rows.2 safe r⟩

private theorem append_flag_run {M : TMN} (rows : DispatchRows M)
    {rev : List Bool} (safe : SafeDispatch 0 rev) (r : List Bool) :
    Reach M (zl breakZero (false :: (rev ++ [true])) r)
      (zc root [true] (rev.reverse ++ true :: r)) :=
  (moveLeft (l := rev ++ [true]) (r := r) rows.carry).trans (return_root rows safe (true :: r))

/-- Turning the selector's skipped zero into a flag returns to the same
decoder word with exactly one additional progress mark. -/
theorem append_flag {rev : List Bool} (safe : SafeDispatch 0 rev) (r : List Bool) :
    let input := zl breakZero (false :: (rev ++ [true])) r
    let output := zc root [true] (rev.reverse ++ true :: r)
    Reach canonicalMachine input output ∧ Reach unmerged input output :=
  ⟨append_flag_run dispatch_rows.1 safe r, append_flag_run dispatch_rows.2 safe r⟩

theorem SafeDispatch.mono {rev : List Bool} {lo hi : Nat}
    (safe : SafeDispatch hi rev) (le : lo ≤ hi) : SafeDispatch lo rev := by
  induction rev generalizing lo hi with
  | nil => trivial
  | cons bit rest ih =>
    have order : nextZeroCount lo bit ≤ nextZeroCount hi bit := by
      cases bit <;> simp [nextZeroCount, le]
    exact ⟨Nat.le_trans order safe.1, ih safe.2 order⟩

theorem SafeDispatch.tail {rev : List Bool} {count : Nat} {bit : Bool}
    (safe : SafeDispatch count (bit :: rev)) : SafeDispatch 0 rev :=
  safe.2.mono (Nat.zero_le _)

theorem SafeDispatch.suffix {front back : List Bool}
    (safe : SafeDispatch 0 (front ++ back)) : SafeDispatch 0 back := by
  induction front with
  | nil => exact safe
  | cons bit rest ih =>
    exact ih (SafeDispatch.tail (bit := bit) safe)

/-- Carry in the reversed instruction word. Overflow writes an extra
zero and moves the left marker one cell earlier. -/
def addressCarry : List Bool → List Bool
  | [] => [false]
  | false :: rest => true :: rest
  | true :: rest => false :: addressCarry rest

private theorem carry_address {M : TMN} (rows : DispatchRows M)
    {rev : List Bool} (safe : SafeDispatch 0 rev) (r : List Bool) :
    Reach M (zl breakZero (rev ++ [true]) r)
      (zc root [true] ((addressCarry rev).reverse ++ r)) := by
  induction rev generalizing r with
  | nil =>
    have erase := moveLeft (l := []) (r := r) rows.carryOne
    have write := moveLeft (l := []) (r := false :: r) rows.carry
    exact erase.trans (write.trans (bounce rows (false :: r)))
  | cons bit rest ih =>
    cases bit with
    | false =>
      have carry := moveLeft (l := rest ++ [true]) (r := r) rows.carry
      have back := return_root rows safe.tail (true :: r)
      simpa only [addressCarry, List.cons_append, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.nil_append] using carry.trans back
    | true =>
      have erase := moveLeft (l := rest ++ [true]) (r := r) rows.carryOne
      simpa only [addressCarry, List.cons_append, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.nil_append] using erase.trans (ih safe.tail (false :: r))

private theorem carry_flags (flags : Nat) (rev : List Bool) :
    addressCarry (List.replicate flags true ++ rev) =
      List.replicate flags false ++ addressCarry rev := by
  induction flags with
  | zero => rfl
  | succ count ih =>
    simpa only [List.replicate_succ, List.cons_append, addressCarry]
      using congrArg (false :: ·) ih

theorem carry_after_flags {rev : List Bool} (safe : SafeDispatch 0 rev)
    (flags : Nat) (r : List Bool) :
    let input := zl breakZero ((List.replicate flags true ++ rev) ++ [true]) r
    let output := zc root [true] ((addressCarry rev).reverse ++ List.replicate flags false ++ r)
    Reach canonicalMachine input output ∧ Reach unmerged input output := by
  have old := carry_address dispatch_rows.1 (safe.ones flags) r
  have new := carry_address dispatch_rows.2 (safe.ones flags) r
  simpa only [carry_flags, List.reverse_append, List.reverse_replicate] using And.intro old new

private theorem skip_zero_run {M : TMN} (rows : DispatchRows M)
    {rev : List Bool} (safe : SafeDispatch 0 rev) (ones : Nat) (r : List Bool) :
    Reach M (zl breakOne (List.replicate ones true ++ false :: (rev ++ [true])) r)
      (zc root [true] ((addressCarry rev).reverse ++ false :: (List.replicate ones false ++ r))) :=
  (scanL rows.breakSkipTrue ones (false :: (rev ++ [true])) r).trans
    ((moveLeft (l := rev ++ [true]) (r := List.replicate ones false ++ r) rows.breakSkipFalse).trans
      (carry_address rows safe (false :: (List.replicate ones false ++ r))))

theorem skip_zero_and_carry {rev : List Bool} (safe : SafeDispatch 0 rev)
    (ones : Nat) (r : List Bool) :
    let input := zl breakOne (List.replicate ones true ++ false :: (rev ++ [true])) r
    let output := zc root [true] ((addressCarry rev).reverse ++ false :: (List.replicate ones false ++ r))
    Reach canonicalMachine input output ∧ Reach unmerged input output :=
  ⟨skip_zero_run dispatch_rows.1 safe ones r, skip_zero_run dispatch_rows.2 safe ones r⟩

private theorem skip_one_run {M : TMN} (rows : DispatchRows M)
    {rev : List Bool} (safe : SafeDispatch 0 rev) (zeros : Nat) (r : List Bool) :
    Reach M (zl continueOne (List.replicate zeros false ++ true :: (rev ++ [true])) r)
      (zc root [true] (rev.reverse ++ false :: (List.replicate zeros false ++ r))) :=
  (scanL rows.continueSkipFalse zeros (true :: (rev ++ [true])) r).trans
    ((moveLeft (l := rev ++ [true]) (r := List.replicate zeros false ++ r) rows.continueSkipTrue).trans
      (return_root rows safe (false :: (List.replicate zeros false ++ r))))

theorem skip_one_to_root {rev : List Bool} (safe : SafeDispatch 0 rev)
    (zeros : Nat) (r : List Bool) :
    let input := zl continueOne (List.replicate zeros false ++ true :: (rev ++ [true])) r
    let output := zc root [true] (rev.reverse ++ false :: (List.replicate zeros false ++ r))
    Reach canonicalMachine input output ∧ Reach unmerged input output :=
  ⟨skip_one_run dispatch_rows.1 safe zeros r, skip_one_run dispatch_rows.2 safe zeros r⟩

end PalomarI0469.Runtime
