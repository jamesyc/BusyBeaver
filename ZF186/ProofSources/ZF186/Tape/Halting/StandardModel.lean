module
public import ZF186.Tape.Reachability
@[expose] public section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF186.BinaryTape
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma stateCode_injective : Function.Injective (stateCode (M:=M)) := by
 intro s t h
 have hq:=modelCantor_injective h
 have hlr:=modelCantor_injective hq.2
 cases s with
 | mk q l r =>
  cases t with
  | mk q' l' r' =>
   have hq':q=q' := hq.1
   have hl':l=l' := hlr.1
   have hr':r=r' := hlr.2
   subst q'; subst l'; subst r'; rfl
lemma codedStep_encoded_iff (c:BinaryTape.Conf) (after:M) :
 codedStep (stateCode (encode c)) after ↔
 ∃c',BinaryTape.step M186.literal c=some c' ∧ after=stateCode (encode c') := by
 constructor
 · rintro ⟨s,t,hs,ht,hstep⟩
   have he:encode c=s := stateCode_injective hs
   subst s
   obtain ⟨c',hc',he'⟩ := (literalStep_encoded_iff c t).mp hstep
   exact ⟨c',hc',ht.trans (congrArg stateCode he')⟩
 · rintro ⟨c',hc',rfl⟩
   exact ⟨encode c,encode c',rfl,rfl,literalStep_of_zip_step c c' hc'⟩
/-- Any external finite physical execution has an actual internally coded history,
in every PA model. This direction does not assert all model histories are standard. -/
lemma physical_run_history (k:Nat) (initial:M) (c c':BinaryTape.Conf) (hist:M)
 (hh:runHistory initial hist) (hhead:modelListHead hist=stateCode (encode c))
 (hr:BinaryTape.run M186.literal k c=some c') :
 ∃hist',runHistory initial hist' ∧ modelListHead hist'=stateCode (encode c') := by
 induction k generalizing c hist with
 | zero =>
  have he:c=c' := Option.some.inj hr
  subst c'
  exact ⟨hist,hh,hhead⟩
 | succ k ih =>
  cases hs:BinaryTape.step M186.literal c with
  | none => simp only [BinaryTape.run,hs] at hr; contradiction
  | some d =>
   have hd:codedStep (modelListHead hist) (stateCode (encode (M:=M) d)) := by
    rw [hhead]
    exact (codedStep_encoded_iff c _).mpr ⟨d,hs,rfl⟩
   exact ih d (modelListCons (stateCode (encode d)) hist)
    (runHistory_extend hh hd) (modelListHead_cons _ _) (by simpa only [BinaryTape.run,hs] using hr)
lemma physical_reach_history (c c':BinaryTape.Conf) (hr:BinaryTape.Reach M186.literal c c') :
 ∃hist:M,runHistory (stateCode (encode c)) hist ∧ modelListHead hist=stateCode (encode c') := by
 obtain ⟨k,hk⟩:=hr
 exact physical_run_history k _ c c' (modelListCons (stateCode (encode c)) 0)
  (runHistory_singleton _) (modelListHead_cons _ _) hk
/-- Only here do we specialize to the standard natural numbers. Strong induction
on the actual linked-list code extracts a finite external physical execution. -/
lemma nat_history_reach (c:BinaryTape.Conf) (hist:Nat)
 (hh:runHistory (stateCode (encode c)) hist) :
 ∃c',BinaryTape.Reach M186.literal c c' ∧ modelListHead hist=stateCode (encode (M:=Nat) c') := by
 induction hist using Nat.strong_induction_on with
 | h hist ih =>
  have hp:0<hist := Nat.pos_of_ne_zero hh.1
  have hrec:=modelList_reconstruct hist hp
  have ht : modelTrace (runEdge (stateCode (encode (M:=Nat) c)))
    (modelListCons (modelListHead hist) (modelListTail hist)) := by
   rw [hrec]; exact hh.2
  have hparts := (modelTrace_cons (runEdge (stateCode (encode (M:=Nat) c)))
   (modelListHead hist) (modelListTail hist)).mp ht
  rcases hparts.2 with ⟨ht0,ha⟩|⟨ht0,hs⟩
  · exact ⟨c,BinaryTape.Reach.refl _ _,ha⟩
  · obtain ⟨d,hd,hhhead⟩ := ih (modelListTail hist) (modelListTail_lt hist hp) ⟨ht0,hparts.1⟩
    rw [hhhead] at hs
    obtain ⟨d',hd',he⟩ := (codedStep_encoded_iff d (modelListHead hist)).mp hs
    exact ⟨d',hd.trans (BinaryTape.Reach.of_step hd'),he⟩
section
open _root_.BinaryTape (Conf zc step run Reach Reach1)
open M186 (literal)

/-! ## Normalized configurations and coded runs -/

def Normal (c : Conf) : Prop := BinaryTape.trim c.l = c.l ∧ BinaryTape.trim c.r = c.r

theorem zc_normal (q : Nat) (l r : List Bool) : Normal (zc q l r) :=
  ⟨BinaryTape.trim_trim l, BinaryTape.trim_trim r⟩

private theorem step_normal {c d : Conf} (h : step literal c = some d) : Normal d := by
  unfold step at h
  split at h
  · simp at h
  · cases h; exact zc_normal _ _ _
  · cases h; exact zc_normal _ _ _

private theorem reach_normal {c d : Conf} (hc : Normal c) (h : Reach literal c d) : Normal d := by
  obtain ⟨k, hk⟩ := h
  induction k generalizing c with
  | zero => cases hk; exact hc
  | succ k ih =>
    simp only [run] at hk
    split at hk
    · simp at hk
    · rename_i c1 h1
      exact ih (step_normal h1) hk

private theorem bitsCode_trim_inj : ∀ {a b : List Bool}, bitsCode (M := Nat) a = bitsCode b →
    BinaryTape.trim a = BinaryTape.trim b
  | [], [], _ => rfl
  | [], b :: bs, h => by
    have hb : bitsCode (M := Nat) (b :: bs) = 0 := h.symm
    simp [bitsCode, bitValue] at hb
    obtain ⟨hb1, hbs⟩ := hb
    have := @bitsCode_trim_inj [] bs (by simpa [bitsCode] using hbs.symm)
    simp [BinaryTape.trim, hb1, ← this]
  | a :: as, [], h => by
    have ha : bitsCode (M := Nat) (a :: as) = 0 := h
    simp [bitsCode, bitValue] at ha
    obtain ⟨ha1, has⟩ := ha
    have := @bitsCode_trim_inj as [] (by simpa [bitsCode] using has)
    simp [BinaryTape.trim, ha1, this]
  | a :: as, b :: bs, h => by
    simp only [bitsCode] at h
    have hab : bitValue (M := Nat) a = bitValue b ∧ bitsCode (M := Nat) as = bitsCode bs := by
      cases a <;> cases b <;> simp [bitValue] at h ⊢ <;> omega
    have h1 : a = b := by cases a <;> cases b <;> simp [bitValue] at hab ⊢
    subst h1
    have := bitsCode_trim_inj hab.2
    simp [BinaryTape.trim_cons, this]

theorem encode_inj {c d : Conf} (hc : Normal c) (hd : Normal d)
    (h : encode (M := Nat) c = encode d) : c = d := by
  obtain ⟨q, l, r⟩ := c
  obtain ⟨q', l', r'⟩ := d
  have hq := congrArg State.q h
  have hl : bitsCode (M := Nat) l = bitsCode l' := congrArg State.left h
  have hr : bitsCode (M := Nat) r = bitsCode r' := congrArg State.right h
  simp only [encode] at hq
  have hq' : q = q' := by simpa using hq
  subst hq'
  have hl' := bitsCode_trim_inj hl
  have hr' := bitsCode_trim_inj hr
  simp only [Normal] at hc hd
  rw [hc.1, hd.1] at hl'; rw [hc.2, hd.2] at hr'
  subst hl'; subst hr'; rfl

private theorem reach_of_model {c d : Conf} (hc : Normal c) (hd : Normal d)
    (h : Reaches (M := Nat) (encode c) (encode d)) : Reach literal c d := by
  obtain ⟨out, ho, he⟩ := h _ _ (runHistory_singleton _) (ZFR.ArithmeticRepresentation.modelListHead_cons _ _)
  obtain ⟨c', hr, hc'⟩ := nat_history_reach c out ho
  have : c' = d := encode_inj (reach_normal hc hr) hd (stateCode_injective (hc'.symm.trans he))
  exact this ▸ hr

theorem reach1_of_model {c d : Conf} (hd : Normal d)
    (h : Reaches1 (M:=Nat) (encode c) (encode d)) : Reach1 literal c d := by
  obtain ⟨next, first, rest⟩ := h
  obtain ⟨mid, step, he⟩ := (literalStep_encoded_iff c next).mp first
  rw [he] at rest
  exact (Reach1.of_step step).trans_reach (reach_of_model (step_normal step) hd rest)

end

lemma blankCode_encoded : blankCode (M:=M)=stateCode (encode (BinaryTape.zc 0 [] [])) := rfl
/-- A standard finite halting run supplies a coded physical halting witness in every PA model. -/
lemma physicalHalts_of_zipHalts
 (h:BinaryTape.Halts M186.literal (BinaryTape.zc 0 [] [])) : physicalHalts (M:=M) := by
 obtain ⟨c,hc,hstop⟩:=h
 obtain ⟨hist,hh,hhead⟩:=physical_reach_history (M:=M) _ c hc
 refine ⟨hist,?_,?_⟩
 · simpa only [blankCode_encoded] using hh
 · intro after hs
   rw [hhead] at hs
   obtain ⟨d,hd,_⟩:=(codedStep_encoded_iff c after).mp hs
   rw [hstop] at hd
   contradiction
/-- A terminal coded history in the standard model yields an ordinary halting run. -/
lemma nat_halts_of_history (initial : BinaryTape.Conf) (hist : Nat)
    (run : runHistory (stateCode (encode initial)) hist)
    (stop : ∀ after, ¬ codedStep (modelListHead hist) after) :
    BinaryTape.Halts M186.literal initial := by
  obtain ⟨c, reached, head⟩ := nat_history_reach initial hist run
  refine ⟨c, reached, ?_⟩
  cases h : BinaryTape.step M186.literal c with
  | none => rfl
  | some d =>
    exfalso
    apply stop (stateCode (encode d))
    rw [head]
    exact (codedStep_encoded_iff c _).mpr ⟨d, h, rfl⟩

/-- The coded halting predicate agrees with literal blank-tape halting over Nat. -/
theorem physicalHalts_nat_iff : physicalHalts (M:=Nat) ↔
    BinaryTape.Halts M186.literal (BinaryTape.zc 0 [] []) := by
  constructor
  · rintro ⟨hist, run, stop⟩
    rw [blankCode_encoded] at run
    exact nat_halts_of_history _ hist run stop
  · exact physicalHalts_of_zipHalts

end ZF186.BinaryTape
