# Assumptions in the set-theory and arithmetic APIs

## Lean axioms

The table records the transitive Lean axiom dependencies of representative exported theorems. From the root Lake project, run `lake env lean .github/checks/Imports/AssumptionReport.lean` after building the imports. The check compares the *exact* set for each declaration. For a published machine theorem, use the machine’s own `formalization/Audit.lean`.

| Declarations | Lean axioms |
| --- | --- |
| `DerivabilityData.no_proof_of_internal_consistency`, `ArithmeticReading.Represents.extension` | None |
| `Pairing.mem_pair`, `Unions.mem_union` | `Classical.choice` |
| `SquareContext.rank_exists`, `SquareContext.cardinal_exists_of_wellOrder`, `ClassUpdate.class_recursion_of_wellOrdering` | `propext`, `Classical.choice`, `Quot.sound` |
| `ZFModel.pureSchemas` | `propext`, `Quot.sound` |
| `Membership.allPowers_exists`, `Membership.hierarchy_agreement`, `ZFModel.rank_exists`, `ZFModel.rank_unique` | `propext`, `Classical.choice`, `Quot.sound` |
| `initialOrdinal_of_wellOrder`, `recursion_of_definable_selector` | `propext`, `Classical.choice`, `Quot.sound` |
| `models_withI3_iff`, `models_properUltrapower_iff`, `ArithmeticCalibration.neg_unprovable` | `propext`, `Classical.choice`, `Quot.sound` |
| `hasI3_iff_witness` | None |
| `Witness.preserves_finite_formula`, `choiceSetup_of_countable_model` | `propext`, `Classical.choice`, `Quot.sound` |

Choosing a Lean inhabitant of the carrier or selecting a witness to the existence of a pair can introduce `Classical.choice` in this report. To prove Choice **in the set model**, one must construct an internal graph that chooses from each member of an arbitrary internal family. The named ZFC adapter obtains that graph from `ordinary.choice`; the generic square and guarded arithmetic contexts do not require it. [Audit source](../.github/checks/Imports/AssumptionReport.lean) · [ZFC adapter](SetTheory/ExpandedZFCContext.lean)

## Object-theory assumptions

| Construction or conclusion | What the caller supplies |
| --- | --- |
| Pair, union, and definable subsets | `Pairing.pair` takes Pairing alone, and `Unions.union` takes Union alone. Ordinary ZF supplies both and the pure membership schemas, including set parameters. `ModelWithSchemas` accepts separate formula classes for Separation and Replacement. For an expanded language, specify which predicates may occur in each schema. Interpreting an extra symbol adds no schema instances on its own. [ZF client](../.github/checks/Imports/ZFRank.lean) · [Schema examples](../.github/checks/Imports/SchemaLanguages.lean) |
| Rank existence and uniqueness | Pure Replacement and set operations construct the powerset update. Pure Separation, Replacement and minima for internal subsets of the successor ordinal give rank existence in both ordinary ZF and recovered squares. Ordinary ZF supplies minima through Foundation. The square adapter uses the ordinal order. Agreement on a transitive domain needs extensionality, pure Separation and internal minima. [Construction](SetTheory/Membership/RankExistence.lean) · [Agreement](SetTheory/Membership/Hierarchy.lean) |
| Injections and cardinal representatives | `MutuallyEmbeddable` means there are two internal injection graphs, one in each direction. The square API uses the same `MutuallyEmbeddable` name. A supplied ordinal representative and pure Separation suffice for minimization. In a Foundation ZF model, a definable internally well-ordering relation on the *particular set* supplies the representative. The square theorem `cardinal_exists_of_wellOrder` takes a well-order of one set. The all-sets version takes `ChoiceFunctions`. [Neutral comparisons](SetTheory/Membership/Cardinal.lean) · [Well-orderable sets](SetTheory/Order/WellOrderableCardinal.lean) · [All-sets corollary](SetTheory/Order/Cardinal.lean) |
| Recursion with several possible outputs | In ZF, a definable function selecting a valid next output gives a transfinite recursion. The square construction first bounds the ranks of candidate outputs, then uses a well-order on the bounding stage. Its AC corollary takes `ChoiceFunctions` to supply those orders. The separate pointed ω-DC sentence concerns a sequence over the model’s own ω from a specified start. An indexed DC principle needs its own statement and calibration. [Definable selection](SetTheory/Recursion/DefinableSelection.lean) · [Rank bounds](SetTheory/Recursion/BoundedSelection.lean) · [AC corollary](SetTheory/Choice/ClassRecursion.lean) · [Pointed ω-DC](SetTheory/Choice/FromChoice.lean) |
| Large-cardinal theory packages | Supply the base axiom set and the named additional sentence or schema. Model decomposition gives both directions for each package. A consistency transfer or an interpretation between two packages requires a separate proof. `withI0`, `withI3`, and `withBerkeley` accept arbitrary bases. ZF and ZFC are separate named presets. The Berkeley ZF preset adds no Choice axiom. Named equational calibration theorems retain their explicit ZFC prerequisites. [Berkeley](Theory/Berkeley/Extension.lean) · [Membership extensions](Logic/Membership/Extensions.lean) · [I₃](Theory/I3/Model.lean) · [I₀ extension](Theory/I0/Extension.lean) · [ZF preset](Theory/I0/ZF.lean) · [ZFC preset](Theory/I0/ZFC.lean) |
| Calibrating an I₃ witness | A nonempty ZF model and a witness to the coded I₃ axiom suffice to prove preservation of each fixed finite-variable formula. The proof constructs internal rows and assignments in that model. The axiom itself quantifies over all its internal syntax codes. [Finite syntax calibration](Theory/I3/FiniteSyntax.lean) |
| Amenable order for equational interpretations | The shared setup for the forward equational interpretations takes a countable ZFC + I₃ model with an enumeration. It extends the model by an order with minima on definable classes and supplies schemas in the expanded language. The resulting rank and embedding data support both the original and guarded equations. [Choice-sensitive setup](Theory/I3/ChoiceSetup.lean) |
| Gödel’s second incompleteness theorem | The implicational argument needs consistency, the derivability conditions and a diagonal sentence. To identify its conclusion with consistency for a particular proof predicate, calibrate the box to that predicate. The arithmetic transfer takes an effective Δ₁ companion extending IΣ₁, consistency transfer, absorption of translated proofs and the implication specific to the machine claim. [Abstract proof](Logic/SecondIncompleteness.lean) · [Arithmetic transfer](Logic/ArithmeticCalibration.lean) |
| Arithmetic truth | Choose the source theory, syntax and interpretation of the relevant arithmetic sentences. Σ₁ soundness concerns that fragment. Consistency rules out a derivation of falsity. Full soundness and existence of an ω-standard model are separate hypotheses. The guarded reading takes membership operations, an internal omega object, and the admitted schemas through `GuardedArithmeticBase` and `GuardedArithmeticModel`; it has no `toZF` obligation. `Arithmetic.OmegaZF` separately constructs these capabilities for ZF and ZFC. For an ordinary ZF model the reading uses the pure schemas. When formulas mention an extra predicate, its expanded schemas are explicit. The Foundation and guarded readings have equivalent carriers. Transporting an assignment along this equivalence preserves evaluation of every formula in the shared Σ syntax. [Arithmetic reading](Logic/Membership/ArithmeticSoundness.lean) · [Agreement](SetTheory/Arithmetic/OmegaAgreement.lean) |

### Definable calculi and effective presentations

`Internal.Tait.IntLogic V` defaults to a Σ₁ provability predicate. A calculus
can instead use a first-order formula with parameters in the arithmetic model.
Its translation theorems use full PA
induction. The effective-enumeration interface separately requires a
parameter-free Σ₁ presentation equivalent to that predicate. A calculus built
from `ProvRules` has its original Σ₁ presentation; a general definable calculus
must supply the additional witness. This requirement belongs to the effective
enumeration interface and is not an extra hypothesis of a machine theorem.
[Internal calculus](Calculus/SevenHead/Internal/Tait/Kernel.lean) ·
[Effective interface](Calculus/SevenHead/Internal/Tait/EffectiveTheory.lean)

### What the I₀ sentence expresses

Over a Foundation model of ZF, `models_properUltrapower_iff` identifies truth of the encoded sentence with the existence of a `HasProperUltrapower` witness, in both directions. The witness gives an even ordinal λ, an ordinal κ ∈ λ, the lower level $V_\lambda$ and the carrier $X = V_{\lambda+1}$. An ultrafilter on the constructible subsets of the carrier and its local collapses represent the class map on L(X) by the relation `MapAt`. The map fixes X, λ and every ordinal below κ, and moves κ. Properness requires the graph of its restriction to $V_\lambda$ to belong to L(X). The stage clause checks elementary restrictions using the model’s own codes.

From that witness, `HasProperUltrapower.class_map` proves totality, unique images in L(X), and the critical-point action. On the resulting class of constructible points, `Witness.classMap_elementary` proves preservation and reflection of each ordinary first-order formula with parameters. Its proof uses cofinality and bounded elementarity. The converse in the sentence calibration starts from the full witness, including its properness, collapse and stage data. Recovering those data from other presentations of an external elementary class embedding would require a further theorem. [Calibration](Theory/I0/ProperUltrapower.lean) · [Witness fields](Theory/I0/Witness.lean) · [Class action](Theory/I0/ClassMap.lean)

### Capabilities below full PA

`ClassicalProof.Arithmetic.ArithmeticLaws` provides successor injectivity, nonzero
successors, and the addition/multiplication recursion equations. It does not
include a predecessor axiom and is not labelled Robinson Q.
`FormulaInduction M admitted` separately supplies induction for a selected class
of named formulas; `FormulaInduction.restrict` restricts that class. `PAModel`
combines the arithmetic laws with induction for every formula. The existing
internal proof-code developments continue to ask for full PA where their proofs
use it. [Interfaces](ClassicalProof/Arithmetic/Syntax.lean) ·
[Weak consumer](../.github/checks/Imports/WeakNamedArithmetic.lean)

### Independent schema languages and optional Choice

`Schemas.restrict` takes one inclusion for Separation and one for Replacement.
`ModelWithSchemas.restrict` preserves the base while restricting either language,
and `mapBase` changes only the base. `Square.Context` defines the choice-free
`SquareContext`; `SetContextWithChoice` adds `ChoiceFunctions` explicitly.
`Choice.ClosedSelection` has no set-theory assumption. The single
`pointed_of_closed_selection` proof requires Z and constructs the sequence over
the model's own omega. `Choice.FromChoice` separately supplies selection from
object-theoretic AC over ZF. [Schema interface](SetTheory/Membership/Context.lean) ·
[Square interface](SetTheory/Square/Context.lean) ·
[Dependent choice](SetTheory/Choice/DependentChoice.lean)
