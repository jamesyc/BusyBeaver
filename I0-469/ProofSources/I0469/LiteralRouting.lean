module
public import I0469.RoutedDecoder
public import I0469.PureDecode
public import Mathlib.Logic.Relation

@[expose] public section
namespace PalomarI0469.Decoder

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-- The reference frontier already records the cells that distinguish
the two histories at the merged state. Keep those cells and project its
control to the literal machine. -/
def literalFrontier (i : Fin frontierCount) : Frontier :=
  let context := frontier i
  { context with target :=
      { context.target with state := if context.target.state = 470 then 39 else context.target.state } }

theorem literal_routing_edges :
    ∀ (i : Fin frontierCount) (bit : Bool),
      edgeOK canonicalMachine machine commonPort canonicalRank 5 literalFrontier successor i bit = true := by
  decide +kernel

theorem literal_initial_frontier : literalFrontier ⟨0, by decide⟩ = ⟨⟨root, [true]⟩, ⟨root, [true]⟩⟩ := by
  decide +kernel

/-- The canonical and released tables stop at the same first runtime
port on any marked decoder tape. -/
theorem literal_first_port (left right : Nat) :
    ∃ finish, commonPort finish.1 = true ∧
      BeforePort canonicalMachine commonPort (root, pushBit true left, right) finish ∧
      BeforePort machine commonPort (root, pushBit true left, right) finish := by
  have agreement := route literal_routing_edges ⟨0, by decide⟩ left right
  simpa only [literal_initial_frontier, Side.config, List.foldr_cons, List.foldr_nil] using agreement

/-! Keep the routing proof on finite windows so its result can also be
used when the exterior tape is valued in an arithmetic model. -/

abbrev WindowRoute (M : BinaryTape.TMN) := Relation.ReflTransGen
  (fun a b : Window => commonPort a.state = false ∧ Window.step M a = some b)

namespace WindowRoute

theorem run {M : BinaryTape.TMN} {a b : Window} (path : WindowRoute M a b) :
    ∃ n, Window.run M n a = some b := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | @head start next edge rest ih =>
    obtain ⟨n, tail⟩ := ih
    exact ⟨n + 1, by simp only [Window.run, edge.2, Option.bind_some, tail]⟩

private theorem suffix {M : BinaryTape.TMN} {a b c : Window} (initial : WindowRoute M a b)
    (full : WindowRoute M a c) (exit : commonPort c.state = true) : WindowRoute M b c := by
  induction initial using Relation.ReflTransGen.head_induction_on generalizing c with
  | refl => exact full
  | @head start next edge rest ih =>
    rcases full.cases_head with same | ⟨other, step, follow⟩
    · subst c
      rw [edge.1] at exit
      contradiction
    · have equal : next = other := Option.some.inj (edge.2.symm.trans step.2)
      subst other
      exact ih follow exit

private theorem eq_at_port {M : BinaryTape.TMN} {a b : Window} (atPort : commonPort a.state = true)
    (path : WindowRoute M a b) : a = b := by
  rcases path.cases_head with same | ⟨_, step, _⟩
  · exact same
  · rw [step.1] at atPort
    contradiction

end WindowRoute

private def attach (w : Window) (left right : List Bool) : Window :=
  ⟨w.state, w.left ++ left, w.right ++ right⟩

private theorem step_attach {M : BinaryTape.TMN} {a b : Window} (edge : Window.step M a = some b)
    (l r : List Bool) : Window.step M (attach a l r) = some (attach b l r) := by
  obtain ⟨q, left, right⟩ := a
  cases right with
  | nil => simp [Window.step] at edge
  | cons bit rest =>
    cases row : M q bit with
    | none => simp [Window.step, row] at edge
    | some action =>
      obtain ⟨write, direction, next⟩ := action
      cases direction with
      | false =>
        cases left with
        | nil => simp [Window.step, row] at edge
        | cons cell restL =>
          have eq : b = ⟨next, restL, cell :: write :: rest⟩ := by simpa [Window.step, row] using edge.symm
          subst b
          simp [attach, Window.step, row]
      | true =>
        have eq : b = ⟨next, write :: left, rest⟩ := by simpa [Window.step, row] using edge.symm
        subst b
        simp [attach, Window.step, row]

private theorem attach_route {M : BinaryTape.TMN} {a b : Window} (route : WindowRoute M a b)
    (l r : List Bool) : WindowRoute M (attach a l r) (attach b l r) := by
  induction route with
  | refl => exact .refl
  | tail rest edge ih => exact .tail ih ⟨edge.1, step_attach edge.2 l r⟩

private theorem walk_route {M : BinaryTape.TMN} {fuel : Nat} {a b : Window}
    (ran : Window.walk M (waiting commonPort) fuel a = some b) : WindowRoute M a b := by
  induction fuel generalizing a with
  | zero =>
    by_cases stop : waiting commonPort a = true
    · have eq : a = b := by simpa [Window.walk, stop] using ran
      subst b
      exact .refl
    · simp [Window.walk, stop] at ran
  | succ fuel ih =>
    by_cases stop : waiting commonPort a = true
    · have eq : a = b := by simpa [Window.walk, stop] using ran
      subst b
      exact .refl
    · cases edge : Window.step M a with
      | none => simp [Window.walk, stop, edge] at ran
      | some next =>
        have inside : commonPort a.state = false :=
          (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr stop)).1
        exact (ih (by simpa [Window.walk, stop, edge] using ran)).head ⟨inside, edge⟩

private def entry (s : Side) (l r : List Bool) : Window := ⟨s.state, s.left ++ l, r⟩

private theorem forget_left (w : Window) (empty : w.right = []) (l r : List Bool) :
    attach w l r = entry ⟨w.state, w.left.take 2⟩ (w.left.drop 2 ++ l) r := by
  simp only [attach, entry, empty, List.nil_append, ← List.append_assoc, List.take_append_drop]

private theorem transfer_window {word : List Bool} {l : List Bool} {i : Fin frontierCount} {last : Window}
    (inside : commonPort (literalFrontier i).source.state = false)
    (canonical : WindowRoute canonicalMachine (entry (literalFrontier i).source l word) last)
    (stopped : commonPort last.state = true) :
    WindowRoute machine (entry (literalFrontier i).target l word) last := by
  induction word generalizing i l with
  | nil =>
    rcases canonical.cases_head with same | ⟨next, edge, _⟩
    · subst last
      change commonPort (literalFrontier i).source.state = true at stopped
      rw [inside] at stopped
      contradiction
    · simp [entry, Window.step] at edge
  | cons bit word ih =>
    have valid := literal_routing_edges i bit
    cases edge : advance canonicalMachine machine commonPort 5 (literalFrontier i) bit with
    | none => simp [edgeOK, edge] at valid
    | some reply =>
      have localRuns := edge
      unfold advance at localRuns
      obtain ⟨a, wa, rest⟩ := Option.bind_eq_some_iff.mp localRuns
      obtain ⟨b, wb, resolved⟩ := Option.bind_eq_some_iff.mp rest
      have prefixA : WindowRoute canonicalMachine (entry (literalFrontier i).source l (bit :: word))
          (attach a l word) := attach_route (walk_route wa) l word
      have prefixB : WindowRoute machine (entry (literalFrontier i).target l (bit :: word))
          (attach b l word) := attach_route (walk_route wb) l word
      have suffix := WindowRoute.suffix prefixA canonical stopped
      by_cases atPort : commonPort a.state = true
      · by_cases agree : a = b
        · subst b
          have same := WindowRoute.eq_at_port (show commonPort (attach a l word).state = true from atPort) suffix
          exact same ▸ prefixB
        · simp [classify, atPort, agree] at resolved
      · by_cases ready : commonPort b.state = false ∧ a.right = [] ∧ b.right = [] ∧ a.left.drop 2 = b.left.drop 2
        · rw [classify, ite_eq_right atPort, ite_eq_left ready] at resolved
          cases (Option.some.inj resolved).symm
          have inRange : successor i bit < frontierCount := by
            by_cases h : successor i bit < frontierCount
            · exact h
            · simp [edgeOK, edge, h] at valid
          let j : Fin frontierCount := ⟨successor i bit, inRange⟩
          have link : literalFrontier j = ⟨⟨a.state, a.left.take 2⟩, ⟨b.state, b.left.take 2⟩⟩ := by
            have check : decide (literalFrontier j = ⟨⟨a.state, a.left.take 2⟩, ⟨b.state, b.left.take 2⟩⟩ ∧
                canonicalRank a.state < canonicalRank (literalFrontier i).source.state) = true := by
              simpa only [edgeOK, edge, inRange, dite_true, j] using valid
            exact (of_decide_eq_true check).1
          rw [forget_left a ready.2.1, ← show (literalFrontier j).source = ⟨a.state, a.left.take 2⟩ from congrArg Frontier.source link] at suffix
          rw [forget_left b ready.2.2.1, ← ready.2.2.2,
            ← show (literalFrontier j).target = ⟨b.state, b.left.take 2⟩ from congrArg Frontier.target link] at prefixB
          have sourceOpen : commonPort (literalFrontier j).source.state = false := by
            rw [link]
            exact Bool.eq_false_iff.mpr atPort
          exact prefixB.trans (ih sourceOpen suffix)
        · simp [classify, atPort, ready] at resolved

/-- Transfer any finite canonical decoder replay to the released table.
The output window includes the complete known tape on both sides. -/
theorem literal_window {word : List Bool} {last : Window}
    (canonical : WindowRoute canonicalMachine ⟨root, [true], word⟩ last)
    (stopped : commonPort last.state = true) : WindowRoute machine ⟨root, [true], word⟩ last := by
  let initial : Fin frontierCount := ⟨0, by decide⟩
  have start : literalFrontier initial = ⟨⟨root, [true]⟩, ⟨root, [true]⟩⟩ := literal_initial_frontier
  have inside : commonPort (literalFrontier initial).source.state = false := by rw [start]; decide +kernel
  have replay : WindowRoute canonicalMachine (entry (literalFrontier initial).source [] word) last := by
    simpa [entry, start] using canonical
  simpa [entry, start] using transfer_window (i := initial) (l := []) inside replay stopped

/-- Read-preserving decoder exits move the complete word to the left. -/
theorem numeric_window {q next : Nat} {word : List Bool}
    (path : Path canonicalDecoder canonicalRank q word next) (right : Runtime.rightExit next = true)
    (left : List Bool) : WindowRoute canonicalMachine ⟨q, left, word⟩ ⟨next, word.reverse ++ left, []⟩ := by
  induction path generalizing left with
  | @exit q next bit write direction row outside =>
    obtain ⟨edge, inside, behavior⟩ := Runtime.decoder_edge row
    obtain ⟨rfl, rfl⟩ := behavior right
    exact .single ⟨inside, by simp [Window.step, edge]⟩
  | @branch q mid next bit tail row _ rest ih =>
    obtain ⟨edge, inside, _⟩ := Runtime.decoder_edge row
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
      (ih right (bit :: left)).head ⟨inside, by simp [Window.step, edge]⟩

private theorem pure_row {q next : Nat} {read write direction : Bool}
    (row : canonicalDecoder q read = some (write, direction, next))
    (pure : Runtime.purePort next = true) : read = true ∧ write = false ∧ direction = false := by
  have checked (i : Fin canonicalLimit) (bit : Bool) :
      (canonicalDecoder i bit).all (fun (write, direction, next) =>
        decide (Runtime.purePort next = true → bit = true ∧ write = false ∧ direction = false)) = true := by
    decide +revert +kernel
  have inside : q < canonicalLimit := by
    by_cases h : q < canonicalLimit
    · exact h
    · simp [canonicalDecoder, canonicalRank, h] at row
  have localRow := checked ⟨q, inside⟩ read
  simp only [row, Option.all_some, decide_eq_true_eq] at localRow
  exact localRow pure

/-- A pure exit erases the final instruction bit and moves back onto the
known left window. Its outside tape is untouched. -/
theorem pure_window {q port : Nat} {word seen rev : List Bool}
    (path : Path canonicalDecoder canonicalRank q word port) (pure : Runtime.purePort port = true)
    (shape : word.reverse ++ seen = true :: rev) :
    WindowRoute canonicalMachine ⟨q, seen ++ [true], word⟩
      ⟨port, (rev ++ [true]).tail, (rev ++ [true]).headD false :: [false]⟩ := by
  induction path generalizing seen with
  | @exit q next read write direction row _ =>
    obtain ⟨rfl, rfl, rfl⟩ := pure_row row pure
    have eq : seen = rev := by simpa using shape
    subst seen
    obtain ⟨edge, inside, _⟩ := Runtime.decoder_edge row
    exact .single ⟨inside, by cases rev <;> simp [Window.step, edge]⟩
  | @branch q mid next bit suffix row _ rest ih =>
    have shape' : suffix.reverse ++ (bit :: seen) = true :: rev := by
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using shape
    obtain ⟨edge, inside, _⟩ := Runtime.decoder_edge row
    exact (ih pure shape').head ⟨inside, by simp [Window.step, edge]⟩

/-- The extra canonical CONT2 state can be eliminated without exposing an
unknown tape cell. It consumes one preceding mark and reaches shared CONT1. -/
theorem continue_two_window (zeros : Nat) (rev tail : List Bool) :
    WindowRoute canonicalMachine
      ⟨canonicalContinueTwo,
        (List.replicate zeros false ++ true :: (rev ++ [true])).tail,
        (List.replicate zeros false ++ true :: (rev ++ [true])).headD false :: tail⟩
      ⟨Runtime.continueOne, (rev ++ [true]).tail,
        (rev ++ [true]).headD false :: false :: (List.replicate zeros false ++ tail)⟩ := by
  have inside : commonPort canonicalContinueTwo = false := by decide +kernel
  have zero : canonicalMachine canonicalContinueTwo false =
      some (false, false, canonicalContinueTwo) := by decide +kernel
  have one : canonicalMachine canonicalContinueTwo true =
      some (false, false, Runtime.continueOne) := by decide +kernel
  induction zeros generalizing tail with
  | zero => exact .single ⟨inside, by cases rev <;> simp [Window.step, one]⟩
  | succ n ih =>
    have rest := ih (false :: tail)
    rw [show List.replicate n false ++ false :: tail = List.replicate (n + 1) false ++ tail by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]] at rest
    apply rest.head
    refine ⟨inside, ?_⟩
    rw [List.replicate_succ, List.cons_append]
    cases n with
    | zero => simp [Window.step, zero]
    | succ n => simp [Window.step, zero, List.replicate_succ]

end PalomarI0469.Decoder
