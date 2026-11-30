module
public import I0469.ArithmeticRegisterControl

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Runtime (tapeRegistersWith putRegister putRegister_at)
open PalomarI0469.Runtime (decodeInstruction canonical_word_length)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem at_registers_definable {start : V} {reserve : List V} {site : List Bool}
    (regs : V → Fin 9 → V) (graphs : ∀ i, 𝚺ᴬ₁-Function₁[V] (fun n => regs n i)) :
    𝚺ᴬ₁-Predicate[V] (fun n => AtRegisters start reserve site (regs n)) := by
  let fixed := reserve.map (fun x => fun _ : V => x)
  let live := List.ofFn (fun i : Fin 9 => fun n : V => regs n i)
  let fields := fixed ++ live.reverse
  have defined (f : V → V) (member : f ∈ fields) : 𝚺ᴬ₁-Function₁[V] f := by
    rcases List.mem_append.mp member with before | after
    · obtain ⟨value, _, rfl⟩ := List.mem_map.mp before
      definability
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp after)
      exact graphs i
  have packed (n : V) : fields.map (fun f => f n) = tapeRegistersWith reserve (regs n) := by
    simp [fields, fixed, live, tapeRegistersWith, List.map_append, List.map_reverse, List.map_ofFn, Function.comp_def]
  simpa only [packed] using model_at_definable (start := start) (word := site) fields defined

theorem AtRegisters.repeat_at {start limit : V} {reserve : List V} {site : List Bool}
    (regs : V → Fin 9 → V) (graphs : ∀ i, 𝚺ᴬ₁-Function₁[V] (fun n => regs n i))
    (initial : AtRegisters start reserve site (regs 0))
    (move : ∀ i < limit, AtRegisters start reserve site (regs i) → AtRegisters start reserve site (regs (i + 1))) :
    ∀ n ≤ limit, AtRegisters start reserve site (regs n) := by
  intro n
  induction n using ISigma1.sigma1_succ_induction with
  | zero => exact fun _ => initial
  | succ i ih =>
    intro fits
    have before := succ_le_iff_lt.mp fits
    exact move i before (ih (le_of_lt before))
  | hP =>
    have family := at_registers_definable (start := start) (reserve := reserve) (site := site) regs graphs
    definability

def scaled (regs δ : Fin 9 → V) (n : V) : Fin 9 → V := fun i => regs i + n * δ i

abbrev transferRegisters (src dst : Fin 9) (r : Fin 9 → V) : Fin 9 → V :=
  putRegister (putRegister r src 0) dst (r dst + r src)

abbrev duplicateRegisters (src a b : Fin 9) (r : Fin 9 → V) : Fin 9 → V :=
  putRegister (putRegister (putRegister r src 0) a (r a + r src)) b (r b + r src)

/-- An internal counter loop repeatedly spends one unit and performs a
fixed register update. The only arithmetic induction is on its clock. -/
theorem AtRegisters.accumulate {start : V} {entry body exit : List Bool} {src : Fin 9}
    {reserve : List V} {r δ : Fin 9 → V} (h : AtRegisters start reserve entry r)
    (test : NativeControl.Decrement entry body exit src) (nonempty : reserve ≠ [])
    (bodyFits : body.length ≤ 131) (exitFits : exit.length ≤ 131) (unchanged : δ src = 0)
    (loop : ∀ s, AtRegisters start reserve body s → AtRegisters start reserve entry (scaled s δ 1)) :
    AtRegisters start reserve exit (putRegister (scaled r δ (r src)) src 0) := by
  let atClock (n : V) := putRegister (scaled r δ n) src (r src - n)
  have begins : atClock 0 = r := by
    funext i
    by_cases h : i = src <;> simp [atClock, putRegister, scaled, h]
  have graphs (i : Fin 9) : 𝚺ᴬ₁-Function₁[V] (fun n => atClock n i) := by
    by_cases same : i = src <;> simp only [atClock, putRegister, scaled, same, ite_true, ite_false] <;> definability
  have step (n : V) (before : n < r src) (here : AtRegisters start reserve entry (atClock n)) :
      AtRegisters start reserve entry (atClock (n + 1)) := by
    let debited := putRegister (atClock n) src (r src - (n + 1))
    have count : (atClock n) src = (r src - (n + 1)) + 1 := by
      simpa only [atClock, putRegister_at, zero_add, add_zero] using (sub_succ_add_succ before (0 : V)).symm
    have moved : AtRegisters start reserve body debited := here.decrement_positive test nonempty bodyFits count
    have updated : scaled debited δ 1 = atClock (n + 1) := by
      funext i
      by_cases same : i = src
      · subst i
        simp [atClock, debited, scaled, unchanged]
      · simp [atClock, debited, scaled, putRegister, same, add_mul, add_assoc]
    exact updated ▸ loop _ moved
  have arrived := AtRegisters.repeat_at (limit := r src) atClock graphs (begins.symm ▸ h) step _ (le_refl _)
  have exhausted : (atClock (r src)) src = 0 := by simp [atClock]
  simpa only [atClock, Arithmetic.sub_self] using arrived.decrement_zero test nonempty exitFits exhausted

theorem decoded_site_fits {word : List Bool} {port rest : Nat}
    (decoded : decodeInstruction 118 root (tapeCode word) = some (word, port, rest)) : word.length ≤ 131 :=
  (canonical_word_length (path_of_decode decoded)).trans (by decide)

theorem drain_entry_fits {a b : NativeControl.Site} {i : Fin 9} (run : NativeControl.Drain a b i) :
    a.length ≤ 131 := by
  obtain ⟨_, _, test, _⟩ := run.rows
  exact decoded_site_fits test.1

theorem AtRegisters.transfer {start : V} {reserve : List V} {r : Fin 9 → V} {a b : List Bool} {src dst : Fin 9}
    (h : AtRegisters start reserve a r) (transfer : NativeControl.Transfer a b src dst)
    (distinct : src ≠ dst) (nonempty : reserve ≠ []) (fits : b.length ≤ 131) :
    AtRegisters start reserve b (transferRegisters src dst r) := by
  obtain ⟨credit, back, _, test, inc, jump⟩ := transfer.rows
  let δ (i : Fin 9) : V := if i = dst then 1 else 0
  have body (s : Fin 9 → V) (there : AtRegisters start reserve credit s) :
      AtRegisters start reserve a (scaled s δ 1) := by
    have update : putRegister s dst (s dst + 1) = scaled s δ 1 := by
      funext i
      by_cases same : i = dst <;> simp [putRegister, scaled, δ, same]
    exact update ▸ (there.increment inc nonempty (decoded_site_fits jump.1)).jump jump (decoded_site_fits test.1)
  have complete := h.accumulate test nonempty (decoded_site_fits inc.1) fits (by simp [δ, distinct]) body
  have update : putRegister (scaled r δ (r src)) src 0 = putRegister (putRegister r src 0) dst (r dst + r src) := by
    funext i
    by_cases first : i = src <;> by_cases second : i = dst <;> simp_all [putRegister, scaled, δ]
  simpa only [update, transferRegisters] using complete

theorem AtRegisters.drain {start : V} {reserve : List V} {r : Fin 9 → V} {a b : List Bool} {i : Fin 9}
    (h : AtRegisters start reserve a r) (drain : NativeControl.Drain a b i)
    (nonempty : reserve ≠ []) (fits : b.length ≤ 131) : AtRegisters start reserve b (putRegister r i 0) := by
  obtain ⟨back, _, test, jump⟩ := drain.rows
  have unchanged (s : Fin 9 → V) (n : V) : scaled s (fun _ => 0) n = s := by
    funext i
    simp [scaled]
  have complete := h.accumulate (δ := fun _ => 0) test nonempty (decoded_site_fits jump.1) fits rfl
    (fun s there => by simpa only [unchanged] using there.jump jump (decoded_site_fits test.1))
  simpa only [unchanged] using complete

theorem AtRegisters.duplicate {start : V} {reserve : List V} {r : Fin 9 → V} {entry exit : List Bool}
    {src a b : Fin 9} (h : AtRegisters start reserve entry r) (dup : NativeControl.Duplicate entry exit src a b)
    (sa : src ≠ a) (sb : src ≠ b) (ab : a ≠ b) (nonempty : reserve ≠ []) (fits : exit.length ≤ 131) :
    AtRegisters start reserve exit (duplicateRegisters src a b r) := by
  obtain ⟨first, second, back, _, test, incA, incB, jump⟩ := dup.rows
  let δ (i : Fin 9) : V := if i = a ∨ i = b then 1 else 0
  have body (s : Fin 9 → V) (there : AtRegisters start reserve first s) :
      AtRegisters start reserve entry (scaled s δ 1) := by
    let raised := putRegister s a (s a + 1)
    have update : putRegister raised b (raised b + 1) = scaled s δ 1 := by
      funext i
      by_cases left : i = a <;> by_cases right : i = b <;>
        simp_all [raised, putRegister, scaled, δ, ab.symm]
    have addA : AtRegisters start reserve second raised := there.increment incA nonempty (decoded_site_fits incB.1)
    have addB := addA.increment incB nonempty (decoded_site_fits jump.1)
    exact update ▸ addB.jump jump (decoded_site_fits test.1)
  have complete := h.accumulate test nonempty (decoded_site_fits incA.1) fits (by simp [δ, sa, sb]) body
  have update : putRegister (scaled r δ (r src)) src 0 =
      putRegister (putRegister (putRegister r src 0) a (r a + r src)) b (r b + r src) := by
    funext i
    by_cases left : i = a <;> by_cases right : i = b <;> by_cases source : i = src <;>
      simp_all [putRegister, scaled, δ]
  simpa only [update, duplicateRegisters] using complete

theorem inc_run_entry_fits {a b : List Bool} {i : Fin 9} {n : Nat}
    (rows : NativeControl.IncRun i a b n) (last : b.length ≤ 131) : a.length ≤ 131 := by
  cases rows with
  | done => exact last
  | step first _ => exact decoded_site_fits first.1

theorem AtRegisters.increment_run {start : V} {reserve : List V} {r : Fin 9 → V} {a b : List Bool}
    {i : Fin 9} {n : Nat} (h : AtRegisters start reserve a r) (rows : NativeControl.IncRun i a b n)
    (nonempty : reserve ≠ []) (fits : b.length ≤ 131) :
    AtRegisters start reserve b (putRegister r i (r i + (n : V))) := by
  revert fits
  induction rows generalizing r with
  | done =>
    intro _
    simpa [I0451.Runtime.putRegister_read] using h
  | step first rest ih =>
    intro fits
    have after := h.increment first nonempty (inc_run_entry_fits rest fits)
    have all := ih after fits
    simpa [I0451.Runtime.putRegister_overwrite, Nat.cast_succ, add_assoc, add_comm (1 : V)] using all

end PalomarI0469.ArithmeticMachine
