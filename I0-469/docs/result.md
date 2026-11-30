# Exact claim and proof status

Let M be the exact 469-state table and T the first-order ZFC + I₀ theory in the
standalone Challenge. `PalomarI0469.Standalone.exactClaim` identifies blank-tape
halting of M with the standard-natural-number truth of `haltingArithmetic`.
It gives a closed membership-language sentence h representing that arithmetic
assertion in every ZF model.

1. If T is consistent, M runs forever and T cannot prove ¬h.
2. If T is arithmetically Σ₁-sound, T can prove neither h nor ¬h.

The proof is assembled in [Solution.lean](../ProofSources/Solution.lean).
[Challenge.lean](../ProofSources/Challenge.lean) gives the exact statement,
including the definition of Σ₁ soundness and the required representation in
every ZF model. The standalone `Provable` predicate is validity in the
specified membership models, with first-order completeness relating it to
ordinary provability. Its `i0Axiom` is the specified proper-ultrapower sentence.
The full theorem passed a clean Linux build and the 505-declaration axiom
audit. Comparator matched all three theorems and both definitions. NanoDa
accepted the full proof. The independent Lean default-kernel replay is
deferred to Palomar. [Verification record](reproduction.md#local-verification)

## Supporting declarations

| Lean declaration | Statement |
| --- | --- |
| `PalomarI0469.loaderReplay` | The machine has exactly 469 working states. All rows have valid targets, and only state 145 reading 1 enters halt. Exact blank-tape replays reach root 7 after 39,753 and 1,005,660 moves. Both statements give the entire tape relative to the head as two binary words. |
| `PalomarI0469.halts_iff_reaches_halt` | The machine halts from blank exactly when it reaches label 469. |
| `PalomarI0469.Window.run_extend` | Every checked finite-window run has the same effect on the known cells for arbitrary tape contents outside the window. The binary state-merge proof uses this theorem for both donor routes. |
| `PalomarI0469.Decoder.canonical_decode` | On every tape with the marker immediately left of the head, the canonical decoder reaches a runtime port in at most 118 moves. The proof covers all input words by induction on the decoder rank. |
| `PalomarI0469.Decoder.routed_decode` | From any marked root tape, the canonical and routed decoders reach the same runtime control with identical full tapes. A kernel check covers 533 pairs of contexts with at most two known left cells per side. |
| `PalomarI0469.Decoder.common_runtime_row`, `common_runtime_target`, `strobe_rows` | Recurrent runtime rows agree except for the INC strobe. A recurrent transition returning to the decoder writes its left-hand marker. The strobe rows are identified explicitly. |
| `PalomarI0469.canonical_loader`, `PalomarI0469.unmerged_loader` | The canonical and routed blank runs reach the exact same marked root tape after 39,769 and 39,753 moves respectively. The proof kernel checks their shared 39,733-move prefix once. |
| `PalomarI0469.Runtime.strobe_agrees` | On a prepared INC frame, both INC entry routes reach the same break-zero configuration with the selected unary block increased by one. The theorem covers arbitrary gap and register-block lengths and arbitrary exterior tape. |
| `PalomarI0469.Runtime.selector_pass` | After an arithmetic instruction is decoded and while its selector is waiting, one pass moves the extra separator one register to the left, preserves all register values, and returns to the same instruction with one more flag. |
| `PalomarI0469.Runtime.selected_increment` | At a decoded INC port with all selector flags present and the delimiter in place, both tables reach the same break-zero configuration with the register incremented. |
| `PalomarI0469.Runtime.decode_issue` | Both exact tables consume the given canonical arithmetic word, stop at its first runtime port, and preserve the uninspected suffix. |
| `PalomarI0469.Runtime.canonical_safe_dispatch` | Every canonical instruction word satisfies the dispatcher's seven-zero bound. |
| `PalomarI0469.Runtime.increment_from_root` | On a sufficiently padded marked register frame, a decoded INC performs all necessary selection passes and increments the intended register in both exact tables. |
| `PalomarI0469.Runtime.increment_step` | From a clean marked frame for a decoded INC, both exact tables increment the selected register and return to the carried instruction address with the same gap. |
| `PalomarI0469.Runtime.decrement_step_positive`, `decrement_step_zero` | From a clean marked DEC frame, a positive register loses one unit and the gap grows by one. A zero register is unchanged and takes the address-skip branch. Both tables return to the same prescribed next root. |
| `PalomarI0469.Runtime.canonical_instruction` | Every canonical decoder exit is an INC or DEC port, a pure instruction port, or halt. |
| `PalomarI0469.Runtime.pure_step`, `pure_headroom` | The pure break and continuation exits update the instruction address and preserve the bank in both exact tables. Removed bits extend the gap, and total headroom never decreases. |
| `PalomarI0469.Runtime.halt_word_halts` | The canonical halt word makes both exact tables halt from the marked root. |
| `PalomarI0469.Runtime.literal_reaches_calibrated`, `calibrated_headroom`, `calibrated_first_instruction` | The literal blank run reaches a clean 201-register frame, with 131 cells of headroom. The decoded word is `0100`, selecting DEC on the nearest register. The last nine register values in tape order are `[0, 0, 0, 0, 1, 0, 0, 0, 3]`. |
| `PalomarI0469.Runtime.ProgramStep.realize`, `ProgramStep.total` | Every normalized address with room for the nine live ranks has an instruction step. The two physical tables realize it, preserving bank length and headroom on every advancing branch. |
| `PalomarI0469.Runtime.literal_halts_iff_program` | Blank-tape halting of the exact literal is equivalent to a finite halting history of the normalized register program from the calibrated state. |
| `PalomarI0469.Runtime.execute_iff_step`, `program_halts_iff_executable` | On a normalized state with room for the nine live registers, the executable interpreter implements the register-step relation. A halt is equivalent to a successful finite advance followed by a halt instruction. |
| `PalomarI0469.Runtime.native_loader_layout`, `native_startup_run` | The loader tape gives the empty address and nine zero live counters. The 173-operation abstract replay reaches the calibrated bank at address `01`, equivalent to `0100` on the tape. |
| `PalomarI0469.Runtime.literal_halts_iff_executable_native` | Literal blank-tape halting is equivalent to an executable finite halting history beginning with the decoded program's clean counters and empty address. |
| `PalomarI0469.halts_iff_unmerged` | On the blank tape the released machine halts exactly when the rehomed, unmerged S32 reference halts. This proof covers arbitrarily long runs and checks the ingress constraints for the two merged nodes. |
| `PalomarI0469.Seed.fresh_empty`, `PalomarI0469.Seed.fresh_nonempty` | On the nine-site seed program, both choices of scratch register implement the same empty-list seed and nonempty-list debit effects. |
| `PalomarI0469.Seed.executable_fresh_empty`, `executable_fresh_nonempty`, `reader_decodes` | The exact interpreter implements both seed effects with the physical register order and reaches the decoder row that decrements the pending proof list. |
| `PalomarI0469.Seed.native_first_reader` | Blank-tape halting is equivalent to halting from the first reader entry, with the first candidate installed and the next candidate counter incremented. |
| `M6.Source.Cantor.pair_decode`, `decode_pair`, `PalomarI0469.NativePairing.tail_lt_header` | The diagonal decoder inverts the native Cantor code, and a decoded tail is strictly smaller than its positive proof-list header. |
| `PalomarI0469.NativeControl.Transfer.run` | A checked loop consisting of a decrement, an increment and a back edge transfers the source counter to a distinct destination counter. |
| `PalomarI0469.NativeReader.read`, `read_both`, `parsed_registers` | The two exact readers take the first two entries of the packed proof list, adding them to AxiomCode and Param1, while leaving the remaining proof list and clearing both scratch counters. |
| `PalomarI0469.NativeReader.native_first_command` | Blank-tape halting is equivalent to halting at the first exit of the command readers, with selector and operand zero and next candidate one. |
| `PalomarI0469.NativeControl.Switch.run`, `PalomarI0469.NativeDispatch.run` | The exact four-test dispatcher routes selectors 0 through 3 to MP, DROP, NIP and EXTRA. A selector of 4 or more enters AX with the residual mode. |
| `PalomarI0469.NativeControl.Compare.run` | The checked paired-decrement loop clears both counters and selects its success continuation exactly when their initial values match. |
| `PalomarI0469.NativeNip.halt`, `miss` | With clear scratches, NIP reaches the halt decoder for cache value 1. On every other cache value it decodes the WFF stack into the cache and returns to the next fresh command. |
| `PalomarI0469.NativeResolver.emit_sound`, `PalomarI0469.NativeDrop.run` | The instruction checker resolves a parameter emitter from the decoder. DROP preserves the old WFF stack beneath the saved accumulator, copies the cache to the accumulator, and returns to the fresh-command boundary. |
| `PalomarI0469.DecoderLookup.decode_eq` | The cached instruction lookup implements the canonical decoder. Its 980 input rows are checked against the canonical table. |
| `PalomarI0469.DecoderRuns.decode_eq` | The decoder that can skip eight equal bits at once returns the same word, port and suffix as the cached lookup decoder. |
| `PalomarI0469.NativeMP.run` | MP constructs the transposed implication probe and checks it against the cache. On a match it emits the operand. Both outcomes return to the fresh-command boundary. |
| `PalomarI0469.AXCheckFirst.checked` | The first AX body segment follows all 36 recorded decoder checkpoints. |
| `PalomarI0469.AXCheckMiddle.checked`, `AXCheckTail.checked` | The next two AX body segments follow 26 checkpoints each, within the per-process memory cap. |
| `PalomarI0469.NativeAX.run` | AX follows the literal setup, compiled formula body, and epilogue on arbitrary registers with clear scratches and a nonempty reserve. |
| `PalomarI0469.AXOutput.output`, `ExtraOutput.output` | Symbolic evaluation gives the AX epilogue and the two closed formula codes left by EXTRA. |
| `PalomarI0469.NativeExtra.run`, `ExtraOutput.run` | The literal EXTRA path clears the parameters, emits both closed words in order, and returns to the fresh command boundary. |
| `PalomarI0469.ExtraChecks.RankOne.checked` | The first rank-axiom segment follows all 28 recorded decoder checkpoints. |
| `PalomarI0469.ExtraChecks.RankTwoFirst.checked`, `RankTwoMiddle.checked` | The first two groups of the second rank segment follow 34 checkpoints each. They peaked at 1,493 and 1,445 MiB of sampled RSS, respectively. |
| `PalomarI0469.ExtraChecks.RankTwoEnd.checked`, `RankThreeFirst.checked` | The second rank segment's final group and the third rank segment's first group follow 31 and 35 checkpoints, respectively. |
| `PalomarI0469.ExtraChecks.ChoiceFirst.checked`, `ChoiceLast.checked` | The two closed-choice body sections follow all 95 recorded decoder checkpoints. The first module also verifies the seven checkpoints in its setup prefix. |
| `PalomarI0469.NativeSchedulerPrep.to_handler` | Each command takes a strictly positive number of interpreter steps from the fresh boundary to its selected handler. The run loads or debits the candidate and reads the selector and operand additively. |
| `PalomarI0469.NativeFormula.eval_code`, `eval_fresh` | The locked formula orientation implements the four tagged constructors. An operand code also provides a fresh variable label for its decoded formula. |
| `PalomarI0469.arithmetic_halts_exact`, `halting_unprovable` | The Σ₁ halting sentence describes the exact literal blank run in the standard natural numbers. If the machine does not halt, arithmetic Σ₁ soundness excludes a proof of halting. |
| `PalomarI0469.ArithmeticMachine.window_run`, `model_loader`, `model_calibration` | Finite physical tape windows and both startup endpoints have the stated arithmetic trace in every model of IΣ₁. |
| `PalomarI0469.ArithmeticMachine.continue_to_root`, `carry_after_flags`, `skip_one_to_root`, `skip_zero_and_carry` | The literal dispatch rules return to the marked decoder root on arithmetic-model tapes with the stated address and padding. |
| `PalomarI0469.ArithmeticMachine.increment_strobe`, `select_preceding`, `decrement_positive`, `decrement_zero` | The literal register-bank routes implement selection, increment and both decrement outcomes on model-valued unary blocks. |
| `PalomarI0469.Decoder.literal_routing_edges`, `literal_window` | The exact table uses the existing 533-context decoder comparison graph and agrees with the canonical decoder's window at the first common runtime port. |
| `PalomarI0469.pointed_subrelation_iff_dc` | The earlier pointed-edge form with terminal vertices is equivalent to pointed Dependent Choice for binary relations. The locked 469-state rebuild uses the closed-domain form. |
| `PalomarI0469.closed_subrelation_iff_dc` | The closed-domain form is equivalent to pointed Dependent Choice for ordinary binary relations. |
| `PalomarI0469.ClosedChoice.models_iff_closed_choice`, `models_iff_kuratowski` | Foundation's first-order sentence for the locked closed-domain clause means that each starting point belongs to a domain closed under its uniquely selected successors. In Zermelo models the machine’s edge predicate is membership of a Kuratowski pair. |
| `PalomarI0469.AxiomBridge.emitted_choice`, `emitted_rank` | The literal words emitted by EXTRA express the specified choice and rank sentences in every irreflexive membership structure. |
| `PalomarI0469.InternalChoice.sentence_iff_pointed`, `zermelo_proves_equivalence` | The closed-domain choice sentence is equivalent to pointed Dependent Choice using sequences indexed by the model's own ω. The equivalence is provable in Foundation's Zermelo theory. |
| `PalomarI0469.RankStage.eval_stage`, `eval_moved`, `filled_moves` | The fused clause gives the stage equation in an arbitrary membership structure. The filled parent forces an actual move whenever the graph is total. |
| `PalomarI0469.RankStatement.models_iff_witness`, `Witness.moved_map` | The standalone first-order rank sentence means exactly that a stage family, coded truth family, identity transfer, and filled moved point exist. The bounded graph gives a total self-map that moves a point. |
| `PalomarI0469.RankStatement.Witness.double_successor_of_witness` | A witness to the emitted rank sentence in a ZF model gives a nontrivial elementary embedding at a double-successor rank. |
| `PalomarI0469.RankStatement.rank_equivalent`, `zf_proves_rank_equivalence` | The emitted sentence and the existence of a nontrivial elementary embedding at a double-successor rank are equivalent. The biconditional is provable in ZF. |
| `PalomarI0469.RankStatement.embedding_at_limit` | A witness can be chosen at a limit height. A successor height would yield a smaller witness by restricting the embedding. |
| `PalomarI0469.SourceBase.BareModel.models_without_foundation` | The source's irreflexivity, extensionality, container and collection principles yield the Foundation library's remaining ZF axioms. |
| `PalomarI0469.RankStage.regularity_of_stages` | Any nonempty internal subfamily of stages has a membership-minimal stage. Separation forms its intersection, which would contain itself if every stage contained an earlier stage in the subfamily. |
| `PalomarI0469.SourceBase.BareModel.wf_basic` | The hereditary well-founded part of the source model satisfies the basic set theory axioms, including Infinity and Foundation. |
| `PalomarI0469.SourceBase.BareModel.wf_zf`, `wf_closedChoice`, `wf_rank` | Relativization transfers the Separation and Replacement schemata. The hereditary model also satisfies the two source assertions when the ambient model does. |
| `PalomarI0469.I0Theory.functionGraph_eval` | The graph predicate used in the target I₀ sentence means membership in the specified function set. |
| `PalomarI0469.I0Witness.Witness.restricts_carrier`, `critical_not_natural` | The carrier restriction of the target I₀ map is elementary for the model's coded formulas and moves its critical point. That point lies outside the model's natural numbers. |
| `PalomarI0469.I0Witness.derived_seed`, `ultrafilter_from_rank_embedding` | At a limit rank, the restriction of the coded rank embedding gives a seed in the next rank. Using that seed gives a constructible ultrafilter of the form required by the target I₀ sentence. |
| `PalomarI0469.I0Witness.canonical_seed_recovers` | Pulling a carrier element’s image back along the canonical seed recovers that element. |
| `PalomarI0469.EffectiveTarget.arithmeticTheory`, `no_proof_of_consistency`, `no_nonhalting_proof` | Foundation's effective arithmetic presentation has the same arithmetic consequences as the specified ZFC + I₀ theory. Gödel II excludes a proof of its own consistency. The nonhalting argument uses a transport to this consistency sentence proved in the target's arithmetic interpretation. |
| `PalomarI0469.Standalone.models_iff`, `consistent_iff`, `arithmetic_sound` | The standalone model definitions express the target theory, its consistency, and arithmetic Σ₁ soundness in the form used by the Foundation proofs. |
| `PalomarI0469.ProofWords.literal_halts_iff_refutation` | The exact blank-tape machine halts precisely when the native proof system derives the contradiction code. Every derivation compiles to a finite command word, and every halting command sequence preserves the proof-store invariant up to its final contradiction check. |
| `PalomarI0469.NativeTheory.nonhalting_of_consistent` | Consistency of the exact native set theory rules out a halting blank-tape run. |
| `PalomarI0469.RankChoiceTheory.nonhalting_of_consistent` | The same conclusion follows from consistency of ZF with ordinary Dependent Choice and a nontrivial elementary embedding at a double-successor rank. |
| `PalomarI0469.NativeFoundation.native_consistent_iff_rank_choice` | At the metatheoretic level, consistency of the exact native theory is equivalent to consistency of ZF with Dependent Choice and the rank embedding. The forward implication uses the hereditary well-founded part of a model. |
| `PalomarI0469.ArithmeticProofWords.refutation_candidate` | In any model of PA, a native proof of contradiction produces a candidate word for the literal search with the required starting bound. |
| `PalomarI0469.NativeInternalLogic.searched_refutation_iff` | In any model of PA, a refutation in the effective search theory is equivalent to a proof of the native contradiction code. |
| `PalomarI0469.NativeInternalLogic.literal_nonhalting_iff_searched_consistent` | Nonhalting of the literal blank run is equivalent to consistency of the effective search theory. |
| `PalomarI0469.NativeInternalLogic.sentence_eval`, `searched_weaker_than_native` | In an irreflexive membership structure, a recoded closed sentence has the same truth value as the original. Every axiom of the effective search presentation follows from the exact native set theory. |
| `PalomarI0469.RelativeHierarchy.class_zf` | The relative constructible class of a set in a model of ZF satisfies ZF. The proof constructs Separation and Replacement using the relative stages. |
| `PalomarI0469.ArithmeticMachine.AtCommand.decode`, `AtRegisters.mp`, `AtRegisters.ax` | In a model of IΣ₁, the literal command entry decodes the packed packet and adds its operand to the live register. MP and AX then have their specified effects on the model-valued registers. |
| `PalomarI0469.NativeFormula.decode_named_code` | Reading a literal native word as a named formula and recoding that formula gives the original word. |
| `PalomarI0469.ArithmeticMachine.AtRegisters.extra` | In a model of IΣ₁, the EXTRA handler emits the exact word for the selected closed axiom and updates the live registers. |
| `PalomarI0469.ArithmeticMachine.AtCommand.run_packet` | Each decoded packet has its specified effect on the literal register bank in a model of IΣ₁. The terminal outcome gives the arithmetical halting assertion. |
| `PalomarI0469.ArithmeticProofWords.safe_command` | In a model of IΣ₁ with no native refutation, a decoded command preserves the proof-store invariant and cannot take the halt branch. |
| `PalomarI0469.ArithmeticMachine.BoundedCommandWith.visits` | A command invariant preserved by each packet persists as the literal arithmetic run empties its queue and reaches any later candidate. |
| `PalomarI0469.ArithmeticMachine.refutation_implies_halt`, `pa_nonhalting_implies_native_consistency` | A refutation in any model of PA makes the literal arithmetic run halt. PA proves that nonhalting implies absence of a native refutation. |
| `PalomarI0469.ArithmeticMachine.pa_halts_iff_native_refutable`, `pa_nonhalting_iff_searched_consistency` | PA proves that the exact literal blank run halts exactly when the native calculus has a refutation. PA proves that nonhalting is equivalent to consistency of the effective search presentation. |
| `PalomarI0469.I0Witness.Witness.restricts_fixed_transitive` | The proper I₀ map has a graph on every fixed transitive set in the relative constructible class. The graph preserves satisfaction of internally finite formulas. |
| `PalomarI0469.I0Witness.Witness.restricts_class_power` | The proper I₀ map fixes the relative constructible power set of its carrier. Its restriction to that power set preserves coded satisfaction and moves the critical point. |
| `PalomarI0469.RelativeHierarchy.rank_in_extension_of_no_new_subsets` | The relative constructible class obtained by adjoining that restriction realizes the rank axiom if adjoining the graph adds no subsets of the carrier. |
| `PalomarI0469.NativeInternalLogic.searched_consistency_iff_native` | The effective search presentation is consistent exactly when the native set theory is consistent. |
| `PalomarI0469.NativeFoundation.searched_consistent_iff_rank_choice` | The effective search presentation is consistent exactly when ZF with Dependent Choice and the rank embedding is consistent. |
| `PalomarI0469.CofinalElementarity.cofinal_elementary` | A cofinal map between ZF models that preserves bounded membership formulas preserves all membership formulas. |
| `PalomarI0469.I0Witness.Witness.classMap_elementary` | The coded proper I₀ map is elementary on its relative constructible model. |
| `PalomarI0469.I0Witness.carrierTheta_exists_unique` | ZF proves there is a least ordinal outside the surjective reach of the carrier, with zero included by convention. |
| `PalomarI0469.RelativeHierarchy.carrier_enumerates_small_stage` | A constructible surjection from the carrier onto an ordinal also gives a constructible surjection onto each stage up to that ordinal. |
| `PalomarI0469.I0Witness.Witness.ultrapower_evaluation_point` | The collapsed identity lies in the fixed carrier. Evaluating the image of any representative graph at that point yields its collapsed value. |
| `PalomarI0469.I0Witness.Witness.with_normalized_measure` | Under successor closure of the height, the measure derived from the proper lower graph realizes the same constructible ultrapower and preserves every field of the I₀ witness. |
| `PalomarI0469.I0Witness.Witness.next_value_exists`, `next_value_unique` | The images of the carrier-enumerated restrictions determine a unique next-map value at each point of the constructible class. |
| `PalomarI0469.RelativeHierarchy.constructible_hull_collapse` | A constructible hull containing the carrier and a given subset has a collapse that fixes both parameters. Each ordinal in the collapse lies below Θ. |
| `PalomarI0469.I0Witness.rank_critical_orbit` | The coded embedding determines the increasing critical orbit on the set model’s own natural numbers. |
| `PalomarI0469.I0Witness.rank_models_i0` | In a ZF model with pointed Dependent Choice, the native rank sentence yields a witness for the exact proper-ultrapower I₀ axiom. |
| `PalomarI0469.RelativeHierarchy.rank_or_limit_height` | A successor-height proper I₀ witness directly supplies the native rank sentence. The other case has successor-closed height. |
| `PalomarI0469.Standalone.assemble_claim` | Given the two consistency transfers, the checked machine equivalence and Gödel II imply the precise standalone independence statement under the stated hypotheses. |
| `PalomarI0469.RelativeHierarchy.class_codedElementary_of_ambient` | A transitive ZF class with the ambient natural numbers inherits the coded elementarity of a graph when both the graph and its domain belong to that class. |
| `PalomarI0469.RelativeHierarchy.class_preservesSatisfaction_iff` | An internal function between two sets preserves coded satisfaction in the class exactly when it preserves it in the ambient model. |
| `PalomarI0469.TransitiveClass.cumulativeLevel_val` | A transitive ZF class containing a cumulative rank and all ambient ordinals computes that rank and all smaller ranks correctly. |
| `PalomarI0469.I0Witness.Witness.fixed_hulls_cover`, `iteration_ordinals_eventually_fixed` | Every point of the relative constructible model has a common fixed hull. Every ambient ordinal is fixed by all iterates after some natural number of the model. |
| `PalomarI0469.I0Witness.Witness.inner_trace_represents`, `inner_trace_onto`, `inner_limit_comparison` | Every constructible trace gives an ambient limit point and every such point has a trace. Late trace values compute equality and membership. |
| `PalomarI0469.I0Witness.Witness.inner_bad_point_iff` | A constructible trace code lies in the ill-founded part precisely when its ambient representative does. |
| `PalomarI0469.I0Witness.Witness.ambient_collapsed_zf` | The transitive collapse satisfies ZF under internal well-foundedness. The theorem `ambient_limit_wellFounded` supplies that premise for the full first limit. |
| `PalomarI0469.I0Witness.Witness.first_limit_elementary`, `first_limit_is_constructible`, `inner_limit_model_iff` | Each finite component maps elementarily into the first limit. Its transitive collapse is the constructible model generated by the image of the carrier, and the original constructible model defines its elements from the proper seed. |
| `PalomarI0469.no_new_diagonal_subsets`, `rank_choice_consistency_of_i0` | Adjoining the diagonal restriction preserves the subsets of the first-limit carrier. Consistency of the specified ZFC + I₀ presentation therefore implies consistency of the searched rank-and-choice theory. |
| `PalomarI0469.nonhalting_of_i0_consistency` | Under the stated consistency assumption, the literal 469-state machine never halts on its blank tape. |

## Reverse model construction and provability

`SetForcing.preserves_halting` supplies the reverse transfer for the interpreted
halting sentence. Given a source rank-and-choice model satisfying that sentence,
it produces a model of the specified ZFC + I₀ theory satisfying the same
sentence. The full proof uses the following steps.

1. `SetForcing.source_for_first_stage` normalizes the countable source model,
   preserving its arithmetic, and provides its proper rank witness and
   cofinal critical sequence. Adjoining the diagonal restriction preserves the
   required subsets of the carrier. `Witness.first_stage_cases` handles the
   case where the smaller ranks already have choice at every shorter length.
2. In the failure case, the least ordinal where choice fails supplies the
   initial regular width. `Iteration.rank_schedule_total` verifies the
   recursively selected cutoffs and short choice at the bounded rank stages.
   `Iteration.outer_history` identifies the exact canonical names and orders
   in the outer table. `Iteration.outer_cutoff_validity` verifies the growth
   of the cutoffs and the required direct-limit supports.
3. `Witness.outer_history_forces_short` supplies short choice in the outer
   prefix generics via inverse-limit reflection. `Iteration.outer_inverse_limit_choice`
   uses the closed quotient tails to carry those shorter lengths to the full
   generic extension. The checked critical sequence combines them into choice
   through the embedding height.
4. `Witness.actual_master_of_rank_failure` supplies a master condition.
   `History.full_rank_has_bounded_names` gives each point below the checked
   height a ground rank name at a bounded prefix. `History.successor_rank_chart`
   gives the next-rank presentation, and `DiagonalGround.target_from_master`
   uses the resulting lift to obtain the target model.
5. `HereditaryReader.assemble_of_arithmetic_preservation` uses the transfer
   for the exact halting sentence together with the PA calibration and the
   effective proof presentation. Gödel's second incompleteness theorem supplies
   the unprovability of nonhalting under consistency. The standalone
   Σ₁-soundness hypothesis supplies the other direction of independence.

The model construction follows the route of Goldberg's Theorems 6.20–6.21
and Corollary 6.22. It uses Schlutzenberg's proper-embedding and diagonal
methods, Cramer's inverse-limit reflection, and Woodin's iteration. The
forcing formulation uses the set-indexed collapse described by Asperó and
Karagila and details of the iteration and master argument described by
Aguilera, Bagaria and Lücke.
[Goldberg](https://arxiv.org/pdf/2006.01084v3#page=55) ·
[Schlutzenberg](https://arxiv.org/abs/2006.01077v4) ·
[Cramer](https://sites.math.rutgers.edu/~ssc127/papers/i0reflection.pdf) ·
[Asperó and Karagila, §8](https://arxiv.org/pdf/1806.04077#page=17) ·
[Aguilera, Bagaria and Lücke, proof of Theorem 6.6](https://arxiv.org/pdf/2411.11568v1#page=35)

## Verification scope

The configured theorem comparisons are `PalomarI0469.Standalone.exactClaim`,
`PalomarI0469.loaderReplay`, and `PalomarI0469.halts_iff_unmerged`.
The configuration also compares `PalomarI0469.Standalone.i0Axiom` and
`PalomarI0469.Standalone.haltingArithmetic`. The allowed axioms in that
configuration are `propext`, `Classical.choice`, and `Quot.sound`.
[Comparator configuration](../comparator.json) · [Axiom audit](../Audit.lean)
