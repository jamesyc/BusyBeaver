module
public import I0_387.Arithmetic.AXCheck
public import I0_387.Arithmetic.AXValues
public import I0_387.Arithmetic.Alias
public import I0_387.Arithmetic.SourceMacros

@[expose] public section

/-! The exact AX source body in arbitrary arithmetic models. A finite local
relation interprets each operator through the previously proved internal
arithmetic loops; pure return addresses are matched by observation. -/
namespace I0_387Native.Program
open I0_387 I0_387.Source
open I0_387.Source.CounterMacros (checks start glyph alphabet membership_properties)
open I0_387.Source.AXSites (site endpoints)
open I0_387Native.Physical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

private theorem checked_letter {i : Nat} {c : Char} (bound : i < 261)
    (letter : AX.ax392[i]? = some c) :
    sourceLetterCheck c (site i) (site (i+1)) = true := by
  simpa [AXCheck.check, Nat.not_le_of_lt bound, letter] using AXCheck.checked i bound

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
attribute [local irreducible] At AtPhysical Seen fullFrame snapshot wordStep List.foldlM

private theorem Seen.ax_operator {nodes : List (Nat × Nat)}
    (closed : StepClosed SourceControl.sourceStep physicalStep (fun n => n ∈ nodes))
    {i c begin s t} (bound : i < 261) (letter : AX.ax392[i]? = some c)
    (allowed : c ∈ alphabet.toList) (moves : wordStep (s : Values V) c = some t)
    (baseStore : Store V) (bottom : V × V)
    (here : Seen SourceControl.sourceStep nodes begin (site i) (snapshot baseStore bottom s)) :
    Seen SourceControl.sourceStep nodes begin (site (i+1)) (snapshot baseStore bottom t) := by
  have verified := (membership_properties allowed).1
  cases desc : glyph c with
  | none => simp [checks,desc] at verified
  | some g =>
    have done := here.source_letter closed allowed desc (checked_letter bound letter)
    rw [word_effect allowed desc moves baseStore bottom] at done
    exact done

private theorem Seen.ax_word {nodes : List (Nat × Nat)}
    (closed : StepClosed SourceControl.sourceStep physicalStep (fun n => n ∈ nodes))
    {word : List Char} {s t : Values V} (fold : word.foldlM wordStep s = some t)
    (allowed : ∀ c ∈ word, c ∈ alphabet.toList) (i : Nat) (bound : i+word.length ≤ 261)
    (spelling : ∀ j, j < word.length → AX.ax392[i+j]? = word[j]?)
    (baseStore : Store V) (bottom : V × V) {begin : V}
    (here : Seen SourceControl.sourceStep nodes begin (site i) (snapshot baseStore bottom s)) :
    Seen SourceControl.sourceStep nodes begin (site (i+word.length)) (snapshot baseStore bottom t) := by
  induction word generalizing i s with
  | nil =>
    rw [List.foldlM_nil] at fold
    have eq : s = t := Option.some.inj fold
    subst t
    simpa only [List.length_nil,Nat.add_zero] using here
  | cons c more ih =>
    cases step : wordStep s c with
    | none => simp [List.foldlM_cons,step] at fold
    | some u =>
      simp only [List.foldlM_cons,step] at fold
      have head : AX.ax392[i]? = some c := by simpa using spelling 0 (by simp)
      have moved := here.ax_operator closed (by simp at bound; omega) head
        (allowed c (by simp)) step baseStore bottom
      have done := ih fold (fun d hd => allowed d (by simp [hd])) (i+1)
        (by simp at bound; omega)
        (by intro j hj
            have h := spelling (j+1) (by simp [hj])
            simpa [Nat.add_assoc,Nat.add_comm 1] using h) moved
      simpa [Nat.add_assoc,Nat.add_comm 1] using done

set_option maxRecDepth 12000 in
private theorem ax_permitted : ∀ c ∈ AX.ax392, c ∈ alphabet.toList := by
  have checked : AX.ax392.all (fun c => alphabet.contains c) = true := by decide +kernel
  simpa using List.all_eq_true.mp checked

set_option maxRecDepth 12000 in
theorem Seen.ax {nodes : List (Nat × Nat)}
    (closed : StepClosed SourceControl.sourceStep physicalStep (fun n => n ∈ nodes))
    {begin : V} (baseStore : Store V) (bottom : V × V) (a b c x : V) (tail : List V)
    (here : Seen SourceControl.sourceStep nodes begin Source.AXSites.entry
      (snapshot baseStore bottom ⟨a,b,c,x::c::tail⟩)) :
    Seen SourceControl.sourceStep nodes begin Source.AXSites.exit
      (snapshot baseStore bottom ⟨a,b,c,
        AX.newBundle axConstructors (AX.factors axConstructors a b c) ::
        AX.reorder (AX.heads axConstructors a b c x) ++ tail⟩) := by
  have size : AX.ax392.length = 261 := by rfl
  have first : site 0 = Source.AXSites.entry := congrArg Prod.fst endpoints
  have last : site 261 = Source.AXSites.exit := congrArg Prod.snd endpoints
  have done := (first ▸ here).ax_word closed (ax_fold a b c x tail) ax_permitted 0
    (by simp only [size,Nat.zero_add,le_refl]) (by intro j hj; simp) baseStore bottom
  simpa only [Nat.zero_add,size,last] using done

end I0_387Native.Program
