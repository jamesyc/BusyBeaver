module

public import Turing.Search.Compiler.PrefixTree.Properties
public import Turing.Search.Compiler.SelectorTree

@[expose] public section

namespace Turing.Compiler.Source

/-- Choose a source for a selector. The dictionary optimization applies to binary forks. -/
structure SelectorPolicy (Key : Type u) where
  source : List Key → SelectorSource
  suffix_binary : ∀ keys, source keys = .dictionarySuffix → keys.length = 2

namespace SelectorPolicy

variable {Key : Type u} {Label : Type v}

def stream : SelectorPolicy Key where
  source _ := .stream
  suffix_binary _ := by intro impossible; cases impossible

/-- Switch to the saved dictionary selector for exactly this ordered pair of keys. -/
def forPair [BEq Key] [LawfulBEq Key] (left right : Key) : SelectorPolicy Key where
  source keys := if keys == [left, right] then .dictionarySuffix else .stream
  suffix_binary keys := by
    intro uses
    split at uses
    · rename_i same
      have eq : keys = [left, right] := beq_iff_eq.mp same
      exact congrArg List.length eq
    · cases uses

theorem forPair_suffix_iff [BEq Key] [LawfulBEq Key] (left right : Key) (keys : List Key) :
    (forPair left right).source keys = .dictionarySuffix ↔ keys = [left, right] := by
  by_cases equal : keys = [left, right] <;> simp [forPair, beq_iff_eq, equal]

variable (policy : SelectorPolicy Key)

/-- A node with one arm emits the head directly. Multiple arms dispatch in their original order. -/
def node {Result : Type (max u w)} (terminal : List Label → Result)
    (emit : Key → Result → Result) (dispatch : SelectorSource → List Result → Result)
    (labels : List Label) (arms : List (Key × Result)) : Result :=
  match arms with
  | [] => terminal labels
  | [(key, child)] => emit key child
  | _ :: _ :: _ => dispatch (policy.source (arms.map Prod.fst)) (arms.map fun (key, child) => emit key child)

/-- Compile with the selected interpretation of terminals, emitted keys, and selector sources. -/
def compile {Result : Type (max u w)} (exhausted : Result) (terminal : List Label → Result)
    (emit : Key → Result → Result) (dispatch : SelectorSource → List Result → Result)
    (tree : PrefixTree Key Label) : Result :=
  tree.fold exhausted terminal (policy.node terminal emit dispatch)

/-- A projection can ignore emitted payloads while retaining selector sources and terminal labels.
For the row selector, a terminal must identify one row. Outgoing edges take priority at forks. -/
def project (tree : PrefixTree Key Label) : SelectorTree Label :=
  (policy.compile (Result := ULift.{u} (SelectorTree Label)) ⟨.fail⟩
    (fun labels => ⟨match labels with | [label] => .leaf label | _ => .fail⟩)
    (fun _ child => child)
    (fun source children => ⟨SelectorTree.branch source (children.map ULift.down)⟩) tree).down

/-- Code generation and a projection agree whenever they agree on the terminal, emission,
and selector operations. Both traversals see the same keys in the same order. -/
theorem compile_map {A : Type (max u w)} {B : Type (max u x)} (f : A → B)
    (emptyA : A) (emptyB : B) (leafA : List Label → A) (leafB : List Label → B)
    (emitA : Key → A → A) (emitB : Key → B → B)
    (dispatchA : SelectorSource → List A → A) (dispatchB : SelectorSource → List B → B)
    (empty_agrees : f emptyA = emptyB)
    (leaf_agrees : ∀ labels, f (leafA labels) = leafB labels)
    (emit_agrees : ∀ key child, f (emitA key child) = emitB key (f child))
    (dispatch_agrees : ∀ source children, f (dispatchA source children) = dispatchB source (children.map f))
    (tree : PrefixTree Key Label) :
    f (policy.compile emptyA leafA emitA dispatchA tree) =
      policy.compile emptyB leafB emitB dispatchB tree := by
  apply PrefixTree.fold_map f _ _ _ _ _ _ empty_agrees leaf_agrees _ tree
  intro labels arms
  cases arms with
  | nil => exact leaf_agrees labels
  | cons head rest =>
    cases rest with
    | nil => exact emit_agrees head.1 head.2
    | cons next tail =>
      simp [node, dispatch_agrees, List.map_map, Function.comp_def, emit_agrees]

end SelectorPolicy
end Turing.Compiler.Source
