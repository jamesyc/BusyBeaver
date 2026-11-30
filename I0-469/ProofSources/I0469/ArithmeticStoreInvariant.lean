module
public import I0469.ArithmeticPackets
public import I0469.ArithmeticRules
public import I0451.ArithmeticHistories
public import I0451.Logic.Tait.Codes

public section
namespace PalomarI0469.ArithmeticProofWords

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization (Iteration cantor cantorLeft cantorRight cantorDecode cantor_zero cantorLeft_pair cantorRight_pair)
open I0451.Logic (Command ProofStore)
open I0451.Logic.Tait (evalb_definable)
open ArithmeticDerivation (Derivable derivesDef derivesDef_eval modelTag)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem compare_iteration {step : V → V} {x y first second n m offset : V}
    (original : Iteration step x first n) (segment : Iteration step y second m)
    (boundary : znth first offset = y) (bounded : offset + m ≤ n) :
    ∀ i ≤ m, znth first (offset + i) = znth second i := by
  intro i
  induction i using ISigma1.sigma1_succ_induction with
  | zero => intro _; rw [add_zero, boundary, segment.begins]
  | succ i ih =>
    intro bound
    have prior := succ_le_iff_lt.mp bound
    have inside : offset + i < n := (add_lt_add_right prior offset).trans_le bounded
    rw [← add_assoc, original.advances _ inside, segment.advances _ prior, ih (le_of_lt prior)]
  | hP => definability

/-- A packed stack carries a proof on each link in its internally
finite decoding history. The empty tail is the native truth word. -/
def DerivableStack (stack : V) : Prop :=
  ∃ n history : V, Iteration cantorRight stack history n ∧ znth history n = 0 ∧
    ∀ i < n, Derivable (cantorLeft (znth history i))

private theorem derivable_defined : 𝚺ᴬ₁-Predicate[V] (Derivable : V → Prop) :=
  (evalb_definable derivesDef).of_iff (fun s => (derivesDef_eval s).symm)

theorem derivable_stack_defined : 𝚺ᴬ₁-Predicate[V] (DerivableStack : V → Prop) := by
  have proof := derivable_defined (V := V)
  have shape : 𝚺ᴬ₁-Predicate[V] (fun stack : V => ∃ n history : V,
    Seq history ∧ lh history = n + 1 ∧ znth history 0 = stack ∧
    (∀ i < n, znth history (i + 1) = cantorRight (znth history i)) ∧
    znth history n = 0 ∧ ∀ i < n, Derivable (cantorLeft (znth history i))) := by definability
  exact shape.of_iff fun _ =>
    ⟨fun ⟨n, h, steps, ended, ready⟩ => ⟨n, h, steps.sequence, steps.size, steps.begins, steps.advances, ended, ready⟩,
      fun ⟨n, h, seq, len, first, step, ended, ready⟩ => ⟨n, h, ⟨seq, len, first, step⟩, ended, ready⟩⟩

theorem DerivableStack.empty : DerivableStack (0 : V) := by
  have run := Iteration.singleton cantorRight (0 : V)
  exact ⟨0, _, run, run.begins, fun _ h => (not_lt_zero h).elim⟩

theorem DerivableStack.push {f tail : V} (head : Derivable f) (rest : DerivableStack tail) :
    DerivableStack (cantor f tail) := by
  obtain ⟨n, old, original, ended, valid⟩ := rest
  obtain ⟨new, run⟩ := Iteration.exists cantorRight (by definability) (cantor f tail) (1 + n)
  have first : znth new 1 = tail := by
    rw [← zero_add (1 : V), run.advances 0 (by simp), run.begins, cantorRight_pair]
  have agrees := compare_iteration run original first (le_refl (1 + n))
  refine ⟨1 + n, new, run, (agrees n (le_refl _)).trans ended, fun i hi => ?_⟩
  by_cases zero : i = 0
  · subst i
    simpa only [run.begins, cantorLeft_pair] using head
  · obtain ⟨j, eq⟩ := eq_succ_of_pos (pos_iff_ne_zero.mpr zero)
    rw [eq, add_comm j 1] at hi ⊢
    have smaller : j < n := lt_of_add_lt_add_left hi
    rw [agrees j (le_of_lt smaller)]
    exact valid j smaller

theorem DerivableStack.pop {stack : V} (known : DerivableStack stack) :
    Derivable (cantorLeft stack) ∧ DerivableStack (cantorRight stack) := by
  obtain ⟨n, old, original, ended, valid⟩ := known
  by_cases zero : n = 0
  · have empty : stack = 0 := original.begins.symm.trans (zero ▸ ended)
    rw [empty]
    have left : cantorLeft (0 : V) = 0 := by simpa only [cantor_zero] using cantorLeft_pair (0 : V) 0
    have right : cantorRight (0 : V) = 0 := by simpa only [cantor_zero] using cantorRight_pair (0 : V) 0
    exact ⟨left.symm ▸ Derivable.single .truth, right.symm ▸ DerivableStack.empty⟩
  · have nonzero := pos_iff_ne_zero.mpr zero
    obtain ⟨m, eq⟩ := eq_succ_of_pos nonzero
    have length : 1 + m = n := (add_comm _ _).trans eq.symm
    obtain ⟨new, run⟩ := Iteration.exists cantorRight (by definability) (cantorRight stack) m
    have boundary : znth old 1 = cantorRight stack := by
      rw [← zero_add (1 : V), original.advances 0 nonzero, original.begins]
    have agrees := compare_iteration original run boundary length.le
    refine ⟨original.begins ▸ valid 0 nonzero, m, new, run, ?_, fun j hj => ?_⟩
    · rw [← agrees m (le_refl _), length, ended]
    · rw [← agrees j (le_of_lt hj)]
      exact valid _ (length ▸ add_lt_add_right hj 1)

private theorem DerivableStack.fold {forms : List V} {tail : V}
    (proof : ∀ f ∈ forms, Derivable f) (rest : DerivableStack tail) :
    DerivableStack (forms.foldr cantor tail) := by
  induction forms with
  | nil => exact rest
  | cons f forms ih =>
    exact (ih (fun e he => proof e (List.mem_cons_of_mem _ he))).push (proof f (by simp))

structure Carried (s : ProofStore V) : Prop where
  top : Derivable s.top
  stack : DerivableStack s.stack
  cache : Derivable s.cache

theorem carried_decode_definable : 𝚺ᴬ₁-Predicate[V] (fun z => Carried (storeDecode z : ProofStore V)) := by
  have proof := derivable_defined (V := V)
  have stack := derivable_stack_defined (V := V)
  have equivalent (z : V) : Carried (storeDecode z : ProofStore V) ↔
      Derivable (storeDecode z).top ∧ DerivableStack (storeDecode z).stack ∧ Derivable (storeDecode z).cache :=
    ⟨fun h => ⟨h.top, h.stack, h.cache⟩, fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩
  have decoded : 𝚺ᴬ₁-Predicate[V] (fun z =>
      Derivable (storeDecode z).top ∧ DerivableStack (storeDecode z).stack ∧ Derivable (storeDecode z).cache) := by
    unfold storeDecode
    definability
  exact decoded.of_iff equivalent

private theorem axioms_carried (mode y f : V) (s : ProofStore V) (known : Carried s) :
    Carried (axioms mode y f s) := by
  have saved := known.stack.push known.top
  have general := Derivable.generalize s.operand known.cache
  have base := saved.push general
  refine ⟨?_, base.fold (fun p member => Derivable.single (.head _ _ _ _ p member)), Derivable.single .truth⟩
  change Derivable (if mode = s.operand ∨ mode = s.cache + y then 0
    else axiomEncoding.bundle s.operand (s.cache + y) mode)
  split
  · exact Derivable.single .truth
  · rename_i distinct
    exact Derivable.single (.bundle _ _ _ (fun h => distinct (.inl h)) (fun h => distinct (.inr h)))

/-- Every command preserves the internally coded store invariant unless
its cache already contains a derivation of contradiction. -/
theorem safe_command (consistent : ¬ Derivable (1 : V)) (cmd : Command V) {s : ProofStore V}
    (known : Carried s) : ∃ t, execute cmd s = some t ∧ Carried t := by
  have truth : Derivable (0 : V) := Derivable.single .truth
  cases cmd with
  | mp p =>
    by_cases matchCode : s.cache = modelTag 0 s.top (s.operand + p)
    · have result := Derivable.detach known.top (matchCode ▸ known.cache)
      exact ⟨⟨s.operand + p, cantor 0 s.stack, s.operand + p, 0⟩, by simp [execute, matchCode],
        result, known.stack.push truth, truth⟩
    · exact ⟨⟨0, s.stack, s.operand + p, 0⟩, by simp [execute, matchCode], truth, known.stack, truth⟩
  | drop p =>
    exact ⟨_, rfl, known.cache, known.stack.push known.top, known.cache⟩
  | nip p =>
    have miss : s.cache ≠ 1 := fun h => consistent (h ▸ known.cache)
    have pop := known.stack.pop
    exact ⟨⟨s.top, (cantorDecode s.stack).2, s.operand + p, (cantorDecode s.stack).1⟩,
      by simp [execute, miss], known.top, pop.2, pop.1⟩
  | extra p =>
    exact ⟨_, rfl, Derivable.single .rank, (known.stack.push known.top).push (Derivable.single .choice), truth⟩
  | ax mode p y f =>
    exact ⟨_, rfl, axioms_carried mode y f {s with operand := s.operand + p} ⟨known.top, known.stack, known.cache⟩⟩

end PalomarI0469.ArithmeticProofWords
