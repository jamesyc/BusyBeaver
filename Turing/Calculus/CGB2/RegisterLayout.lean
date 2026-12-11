/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See Turing/NOTICE.md.
-/
module

public import Turing.RegisterMachine.Basic
/-! The register order of the enumerator, uniform in the register value type. -/

@[expose] public section

namespace Turing.Calculus.CGB2.RegisterLayout

variable {A : Type}

def registers (np t w a d h s1 s2 pl : A) : Fin 9 → A
  | ⟨0, _⟩ => np
  | ⟨1, _⟩ => t
  | ⟨2, _⟩ => w
  | ⟨3, _⟩ => a
  | ⟨4, _⟩ => d
  | ⟨5, _⟩ => h
  | ⟨6, _⟩ => s1
  | ⟨7, _⟩ => s2
  | ⟨8, _⟩ => pl

theorem write_0 (np t w a d h s1 s2 pl v : A) :
    Turing.RegisterMachine.write (registers np t w a d h s1 s2 pl) ⟨0, by decide⟩ v =
      registers v t w a d h s1 s2 pl := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

theorem write_1 (np t w a d h s1 s2 pl v : A) :
    Turing.RegisterMachine.write (registers np t w a d h s1 s2 pl) ⟨1, by decide⟩ v =
      registers np v w a d h s1 s2 pl := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

theorem write_2 (np t w a d h s1 s2 pl v : A) :
    Turing.RegisterMachine.write (registers np t w a d h s1 s2 pl) ⟨2, by decide⟩ v =
      registers np t v a d h s1 s2 pl := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

theorem write_3 (np t w a d h s1 s2 pl v : A) :
    Turing.RegisterMachine.write (registers np t w a d h s1 s2 pl) ⟨3, by decide⟩ v =
      registers np t w v d h s1 s2 pl := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

theorem write_4 (np t w a d h s1 s2 pl v : A) :
    Turing.RegisterMachine.write (registers np t w a d h s1 s2 pl) ⟨4, by decide⟩ v =
      registers np t w a v h s1 s2 pl := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

theorem write_5 (np t w a d h s1 s2 pl v : A) :
    Turing.RegisterMachine.write (registers np t w a d h s1 s2 pl) ⟨5, by decide⟩ v =
      registers np t w a d v s1 s2 pl := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

theorem write_6 (np t w a d h s1 s2 pl v : A) :
    Turing.RegisterMachine.write (registers np t w a d h s1 s2 pl) ⟨6, by decide⟩ v =
      registers np t w a d h v s2 pl := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

theorem write_7 (np t w a d h s1 s2 pl v : A) :
    Turing.RegisterMachine.write (registers np t w a d h s1 s2 pl) ⟨7, by decide⟩ v =
      registers np t w a d h s1 v pl := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

theorem write_8 (np t w a d h s1 s2 pl v : A) :
    Turing.RegisterMachine.write (registers np t w a d h s1 s2 pl) ⟨8, by decide⟩ v =
      registers np t w a d h s1 s2 v := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

end Turing.Calculus.CGB2.RegisterLayout
