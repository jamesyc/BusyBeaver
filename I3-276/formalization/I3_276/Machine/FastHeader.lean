module
public import I3_276.Machine.Header
@[expose] public section

open I3_276.Shared
namespace I3_276.VM.Header

/-- Place a run of identical known bits below a sentinel-terminated word. -/
def repeatBits (b : Bool) (n x : Nat) : Nat := 2^n*x + (2^n-1)*b.toNat

private theorem repeat_succ (b : Bool) (n x : Nat) :
    repeatBits b (n+1) x = push b (repeatBits b n x) := by
  have pos := Nat.two_pow_pos n
  have eq : 2 ^ (n+1) * x = 2 * (2 ^ n*x) := by rw [Nat.pow_succ, Nat.mul_comm (2^n) 2,Nat.mul_assoc]
  simp only [repeatBits,eq,push]
  cases b <;> simp [Nat.pow_succ] <;> omega

private theorem repeat_push (b : Bool) (n x : Nat) :
    repeatBits b n (push b x) = push b (repeatBits b n x) := by
  induction n with
  | zero => simp [repeatBits]
  | succ n ih => rw [repeat_succ,ih,repeat_succ]

private theorem push_read (b : Bool) (x : Nat) : push b x % 2 = b.toNat := by
  cases b <;> simp [push,Nat.add_mod]

private theorem push_tail (b : Bool) (x : Nat) : push b x / 2 = x := by
  cases b <;> simp [push] <;> omega

private theorem single {q : Nat} {d b w : Bool} (valid : q < machine.workingStates)
    (row : machine.table.lookup (2 * q + b.toNat) = 4*q + 2*w.toNat + d.toNat) (x y : Nat)
    (known : x ≠ 0) (back : y ≠ 0) :
    advance ⟨q,d,y,push b x⟩ = some ⟨q,d,push w y,x⟩ := by
  have width : ¬ push b x < 2 := by cases b <;> simp [push] <;> omega
  have safe : ¬ q ≥ machine.workingStates := by omega
  have dir : ((4*q + 2*w.toNat + d.toNat) % 2 == 1) = d := by
    cases w <;> cases d <;> simp <;> omega
  have write : ((4*q + 2*w.toNat + d.toNat)/2%2 == 1) = w := by
    cases w <;> cases d <;> simp <;> omega
  have next : (4*q + 2*w.toNat + d.toNat)/4 = q := by cases w <;> cases d <;> simp <;> omega
  simp [advance,width,back,safe,push_read,row,push_tail,dir,write,next]

private theorem slide {q : Nat} {d b w : Bool} (valid : q < machine.workingStates)
    (row : machine.table.lookup (2 * q + b.toNat) = 4*q + 2*w.toNat + d.toNat)
    (n x y : Nat) (known : x ≠ 0) (back : y ≠ 0) (l r : List Atom) :
    Trace (extend (State.mk q d y (repeatBits b n x)).window l r)
      (extend (State.mk q d (repeatBits w n y) x).window l r) := by
  induction n generalizing y with
  | zero => simp [repeatBits]; exact .refl _
  | succ n ih =>
    have pos : repeatBits b n x ≠ 0 := by
      have : 0 < 2^n*x := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
      unfold repeatBits
      omega
    have by' : push w y ≠ 0 := by cases w <;> simp [push] <;> omega
    rw [repeat_succ,repeat_succ]
    exact .trans (.step (symStep_extend (advance_sound (single valid row _ _ pos back)) l r))
      (by simpa only [repeat_push] using ih (push w y) by')

/-- Skip eight identical binary cells if the literal transition keeps both
its direction and its state. The front sentinel must lie outside the run. -/
def skip (s : State) : Option State :=
  let byte := s.front % 256
  let b := byte == 255
  if s.front < 256 || (byte != 0 && !b) || s.rear == 0 || s.q ≥ machine.workingStates then none else
    let row := machine.table.lookup (2 * s.q + b.toNat)
    let w := row / 2 % 2 == 1
    if row == 4*s.q + 2*w.toNat + s.dir.toNat then
      some ⟨s.q,s.dir,repeatBits w 8 s.rear,s.front/256⟩
    else none

private theorem skip_trace {s t : State} (ok : skip s = some t) (l r) :
    Trace (extend s.window l r) (extend t.window l r) := by
  rcases s with ⟨q,d,y,f⟩
  simp only [skip] at ok
  split at ok <;> try contradiction
  rename_i safe
  split at ok <;> try contradiction
  rename_i row
  obtain rfl := Option.some.inj ok
  simp only [Bool.or_eq_true, Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.not_eq_true',
    not_or] at safe
  have bound : 256 ≤ f := by omega
  have x : f/256 ≠ 0 := by omega
  have byte : f = repeatBits (f % 256 == 255) 8 (f/256) := by
    by_cases h : f % 256 = 255
    · simp [repeatBits,h,show (f % 256 == 255) = true from beq_iff_eq.mpr h]; omega
    · have z : f % 256 = 0 := by simpa [h] using safe.1.1.2
      simp [repeatBits,h,z]; omega
  have proof := slide (b := f % 256 == 255) (by omega : q < machine.workingStates)
    (beq_iff_eq.mp row) 8 (f/256) y x (by omega) l r
  simpa only [← byte] using proof

def scan (stop : State → Bool) : Nat → State → Option State
  | 0,_ => none
  | n+1,s =>
    if stop s then some s else
      match skip s with
      | some t => scan stop n t
      | none => (advance s).bind (scan stop n)

theorem scan_trace {stop fuel s t} (ok : scan stop fuel s = some t) (l r) :
    Trace (extend s.window l r) (extend t.window l r) := by
  induction fuel generalizing s with
  | zero => simp [scan] at ok
  | succ n ih =>
    by_cases done : stop s
    · simp [scan,done] at ok; subst_vars; exact .refl _
    cases next : skip s with
    | some u => exact .trans (skip_trace next l r) (ih (by simpa [scan,done,next] using ok))
    | none =>
      cases first : advance s with
      | none => simp [scan,done,next,first] at ok
      | some u =>
        exact .trans (.step (symStep_extend (advance_sound first) l r))
          (ih (by simpa [scan,done,next,first] using ok))

def fastSeek (stop : State → Bool) (fuel : Nat) (s : State) : Option State :=
  if stop s then some s else (advance s).bind (scan stop fuel)

theorem fastSeek_first {stop fuel s t} (start : stop s = false)
    (h : fastSeek stop fuel s = some t) (l r) :
    FirstTrace (extend s.window l r) (extend t.window l r) := by
  cases e : advance s with
  | none => simp [fastSeek,start,e] at h
  | some u => exact ⟨_,symStep_extend (advance_sound e) l r,
      scan_trace (by simpa [fastSeek,start,e] using h) l r⟩

theorem fastSeek_trace {stop fuel s t} (h : fastSeek stop fuel s = some t) (l r) :
    Trace (extend s.window l r) (extend t.window l r) := by
  cases done : stop s with
  | false =>
    obtain ⟨u,step,tail⟩ := fastSeek_first done h l r
    exact .trans (.step step) tail
  | true => simp [fastSeek,done] at h; subst_vars; exact .refl _

end I3_276.VM.Header
