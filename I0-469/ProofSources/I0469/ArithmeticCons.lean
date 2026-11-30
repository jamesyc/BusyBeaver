module
public import I0469.ArithmeticStack
public import I0469.NativeCons

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization (cantor cantorLeft cantorRight cantor_zero writeUnpaired modelPaired)
open I0451.Runtime (putRegister)
open NativeControl (Site atSite)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def consRegisters (r : Fin 9 → V) : Fin 9 → V :=
  putRegister (putRegister r 2 (cantorRight (r 2))) 1 (4 * cantor (r 1) (cantorLeft (r 2)))

private theorem scale_four {start : V} {reserve : List V} {r : Fin 9 → V} {stem exit : Site}
    (h : AtRegisters start reserve (atSite stem "110") r) (rows : NativeCons.Cons stem exit)
    (nonempty : reserve ≠ []) (fits : exit.length ≤ 131) :
    AtRegisters start reserve exit (putRegister (putRegister r 7 0) 1 (r 1 + 4 * r 7)) := by
  let δ (i : Fin 9) : V := if i = 1 then 4 else 0
  have moves (s : Fin 9 → V) (body : AtRegisters start reserve (atSite stem "111000") s) :
      AtRegisters start reserve (atSite stem "110") (scaled s δ 1) := by
    have same : putRegister s 1 (s 1 + 4) = scaled s δ 1 := by
      funext i
      by_cases top : i = 1 <;> simp [putRegister, scaled, δ, top]
    have credit := body.increment_run rows.credit nonempty (decoded_site_fits rows.back.1)
    simp only [Nat.cast_ofNat] at credit
    exact same ▸ credit.jump rows.back (decoded_site_fits rows.test.1)
  have complete := h.accumulate rows.test nonempty
    (inc_run_entry_fits rows.credit (decoded_site_fits rows.back.1)) fits (by simp [δ]) moves
  have output : putRegister (scaled r δ (r 7)) 7 0 = putRegister (putRegister r 7 0) 1 (r 1 + 4 * r 7) := by
    funext i
    by_cases top : i = 1 <;> by_cases work : i = 7 <;> simp_all [putRegister, scaled, δ, mul_comm]
  exact output ▸ complete

theorem AtRegisters.cons {start : V} {reserve : List V} {r : Fin 9 → V} {stem exit : Site}
    (h : AtRegisters start reserve (atSite stem "000") r) (rows : NativeCons.Cons stem exit)
    (nonempty : reserve ≠ []) (first : r 6 = 0) (second : r 7 = 0) (fits : exit.length ≤ 131) :
    AtRegisters start reserve exit (consRegisters r) := by
  let unpacked := writeUnpaired (putRegister r 2 0) (r 2)
  let restored := putRegister (putRegister unpacked 7 0) 2 (unpacked 2 + unpacked 7)
  let packed := modelPaired 1 6 7 restored
  have unpair : AtRegisters start reserve (atSite stem "010") unpacked := by
    simpa only [unpacked, first, second, cantor_zero, zero_add] using
      h.unpair rows.unpack (by decide) (by decide) nonempty (transfer_entry_fits rows.restore)
  have restore : AtRegisters start reserve (atSite stem "1000") restored :=
    unpair.transfer rows.restore (by decide) nonempty (pair_entry_fits rows.pack)
  have prep : AtRegisters start reserve (atSite stem "110") packed :=
    restore.pair rows.pack (by decide) (by decide) (by decide) nonempty (decoded_site_fits rows.test.1)
  have result := scale_four prep rows nonempty fits
  have output : putRegister (putRegister packed 7 0) 1 (packed 1 + 4 * packed 7) = consRegisters r := by
    funext i
    by_cases top : i = 1 <;> by_cases floor : i = 2 <;> by_cases six : i = 6 <;> by_cases seven : i = 7 <;>
      simp_all [consRegisters, packed, restored, unpacked, modelPaired, writeUnpaired, putRegister,
        I0451.Runtime.scratchOne, I0451.Runtime.scratchTwo]
  exact output ▸ result

theorem cons_path {a b : Site} {tag : Nat} (route : NativeCons.resolve a tag = some b) :
    ∃ stem exit, a = atSite stem "000" ∧ NativeCons.Cons stem exit ∧ NativeControl.IncRun 1 exit b tag := by
  let stem := a.take (a.length - 3)
  by_cases source : a = atSite stem "000"
  · simp only [NativeCons.resolve, show a.take (a.length - 3) = stem from rfl, ite_eq_left source] at route
    obtain ⟨⟨body, exit⟩, _, next⟩ := Option.bind_eq_some_iff.mp route
    by_cases valid : NativeCons.Cons.Check stem exit
    · simp only [ite_eq_left valid] at next
      exact ⟨stem, exit, source, NativeCons.Cons.ofCheck valid, NativeResolver.increments_sound next⟩
    · simp [valid] at next
  · simp [NativeCons.resolve, stem, source] at route

theorem AtRegisters.cons_resolved {start : V} {reserve : List V} {r : Fin 9 → V} {a b : Site} {tag : Nat}
    (h : AtRegisters start reserve a r) (route : NativeCons.resolve a tag = some b)
    (nonempty : reserve ≠ []) (first : r 6 = 0) (second : r 7 = 0) (fits : b.length ≤ 131) :
    AtRegisters start reserve b (putRegister (consRegisters r) 1 (consRegisters r 1 + (tag : V))) := by
  obtain ⟨stem, exit, rfl, roads, increments⟩ := cons_path route
  exact (h.cons roads nonempty first second (inc_run_entry_fits increments fits)).increment_run increments nonempty fits

end PalomarI0469.ArithmeticMachine
