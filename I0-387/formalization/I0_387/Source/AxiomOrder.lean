module
public import I0_387.Source.ExtraWord
public import I0_387.Support.Implicational

@[expose] public section

/-! Parametric AX audit. Constructor and operand values are opaque throughout.
Both identities hold for an arbitrary stack suffix and at arbitrary input
parameters, with no evaluated Cantor numerals. -/
namespace I0_387.Source.AX

structure Constructors (α : Type) where
  imp : α → α → α
  mem : α → α → α
  all : α → α → α
  eq : α → α → α
  bot : α

variable {α : Type} (K : Constructors α)
def neg (p : α) := K.imp p K.bot
def conj (p q : α) := neg K (K.imp p (neg K q))
def ex (i p : α) := neg K (K.all i (neg K p))
def subset (i a b : α) := K.all i (K.imp (K.mem i a) (K.mem i b))

/-- The symbolic constructors of the archived 469-state AX body, with heads
numbered in its final stack order. -/
def heads (a b c x : α) :=
  [ex K a (K.eq a b),
   K.imp (K.all a (K.imp b c)) (K.imp (K.all a b) (K.all a c)),
   K.imp (K.eq a b) (K.imp (K.mem c a) (K.mem c b)),
   K.imp (K.all a (K.all b c)) (K.all b (K.all a c)),
   K.imp (K.eq c a) (K.imp (K.mem c b) (K.mem a b)),
   K.imp (ex K a (K.all a b)) b,
   K.imp (K.eq c a) (K.imp (K.eq c b) (K.eq a b)),
   K.imp (K.imp (K.imp c x) a) (K.imp (K.imp a c) (K.imp b c))]

structure Factors (α : Type) where
  container : α
  extensionality : α
  vacuousMem : α
  vacuousEq : α
  collection : α

def factors (a b c : α) : Factors α :=
  ⟨ex K b (conj K (K.all a (K.imp (K.mem a b)
      (conj K (ex K c (conj K (K.all b (K.imp (subset K c b a) (K.mem b c))) (K.mem c b)))
        (subset K c a b)))) (K.mem c b)),
    K.imp (subset K c a b) (K.imp (subset K c b a) (K.eq a b)),
    K.imp (K.mem a b) (K.all c (K.mem a b)),
    K.imp (K.eq a b) (K.all c (K.eq a b)),
    ex K c (conj K (K.all a (K.imp (K.mem a b) (K.all b
      (K.imp c (ex K b (conj K c (K.mem b c))))))) (K.all b (K.imp (K.mem b c) (ex K a c))))⟩

def oldBundle (f : Factors α) :=
  conj K f.container (conj K f.extensionality (conj K (conj K f.vacuousMem f.vacuousEq) f.collection))
def newBundle (f : Factors α) :=
  conj K (conj K f.container (conj K f.extensionality f.vacuousEq)) (conj K f.collection f.vacuousMem)

def step (a b c : α) (s : List α) (op : Char) : Option (List α) := do
  match op with
  | 'a' => return a :: s
  | 'b' => return b :: s
  | 'c' => return c :: s
  | '1' => return K.bot :: s
  | k =>
    let r :: l :: rest := s | none
    let f ← match k with
      | 'i' => some K.imp | 'm' => some K.mem | 'u' => some K.all | 'e' => some K.eq | _ => none
    return f l r :: rest

def run (w : List Char) (a b c x : α) (tail : List α) :=
  w.foldlM (step K a b c) (x :: c :: tail)

def ax469 : List Char :=
  chars! "iaiacibciiicaecbeabeiiaabu1iu1ibicaecbmabmiiabcuubacuuiabecamcbmiiabciuabuacuiiaabe1iu1ibaabmcbccbmcamiubcmiucbm1ii1i1iu1iccamcbmiu1ii1iiucbm1ii1i1iu1iccamcbmiuccbmcamiuabeiiabmcabmuiabecabeui1ii1icaabmbcbcbcm1ii1i1iu1iiuiubbcmac1iu1iiu1ii1i1iu1i1ii1i1ii1i1ii1i"

def ax392 : List Char :=
  chars! "iaiacibciiiabcuubacuuicaecbeabeiiabecamcbmiiaabu1iu1ibicaecbmabmiiabciuabuacuiiaabe1iu1ibaabmcbccbmcamiubcmiucbm1ii1i1iu1iccamcbmiu1ii1iiucbm1ii1i1iu1iccamcbmiuccbmcamiuabeiiabecabeui1ii1i1ii1icaabmbcbcbcm1ii1i1iu1iiuiubbcmac1iu1iiu1ii1i1iu1iabmcabmui1ii1i1ii1i"

def reorder : List α → List α
  | [a,b,c,d,e,f,g,h] => [a,b,e,f,c,g,d,h]
  | other => other

set_option maxRecDepth 4000 in
theorem old_output (a b c x : α) (tail : List α) :
    run K ax469 a b c x tail = some (oldBundle K (factors K a b c) :: heads K a b c x ++ tail) := by rfl

set_option maxRecDepth 4000 in
theorem new_output (a b c x : α) (tail : List α) :
    run K ax392 a b c x tail =
      some (newBundle K (factors K a b c) :: reorder (heads K a b c x) ++ tail) := by rfl

theorem reorder_perm (a b c x : α) : (reorder (heads K a b c x)).Perm (heads K a b c x) := by
  have indices : ([0,1,4,5,2,6,3,7] : List Nat).Perm [0,1,2,3,4,5,6,7] := by decide
  exact indices.map (fun i => (heads K a b c x).getD i x)

open I0_387.Implicational

/-- Fixed derivations in the minimal implicational calculus. These terms use
the guard's literal falsity parameter only as a common return formula. -/
theorem old_to_new (f : Factors α) : Proof K.imp [] (K.imp (oldBundle K f) (newBundle K f)) :=
  impProof% fun h => fun k =>
    h (fun a => fun bc => bc (fun b => fun ce => ce (fun cd => fun e =>
      cd (fun c => fun d => k (fun m => m a (fun n => n b d)) (fun m => m e c)))))

theorem new_to_old (f : Factors α) : Proof K.imp [] (K.imp (newBundle K f) (oldBundle K f)) :=
  impProof% fun h => fun k =>
    h (fun abd => fun ec => abd (fun a => fun bd => bd (fun b => fun d =>
      ec (fun e => fun c => k a (fun m => m b (fun n => n (fun o => o c d) e))))))

end I0_387.Source.AX
