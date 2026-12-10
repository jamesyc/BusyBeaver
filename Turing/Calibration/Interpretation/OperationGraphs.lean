module
public import Turing.Calibration.Interpretation.RelationalFormulas
public import Turing.FirstOrder.Relationalization.Operations
@[expose] public section

namespace Turing.Calibration

abbrev operationAtom := @Turing.FirstOrder.Relationalization.operationAtom FilterLanguage
abbrev operationTotal := @Turing.FirstOrder.Relationalization.operationTotal FilterLanguage
abbrev operationUnique := @Turing.FirstOrder.Relationalization.operationUnique FilterLanguage (inferInstance : FilterLanguage.Eq)
abbrev graphSymbol_eval := @Turing.FirstOrder.Relationalization.graphSymbol_eval FilterLanguage (inferInstance : FilterLanguage.Eq)
abbrev graphOutput := @Turing.FirstOrder.Relationalization.graphOutput FilterLanguage
abbrev operationTotal_eval := @Turing.FirstOrder.Relationalization.operationTotal_eval FilterLanguage (inferInstance : FilterLanguage.Eq)
abbrev operationUnique_eval := @Turing.FirstOrder.Relationalization.operationUnique_eval FilterLanguage (inferInstance : FilterLanguage.Eq)
abbrev HasOperationGraphs := @Turing.FirstOrder.Relationalization.HasOperationGraphs FilterLanguage
noncomputable abbrev restoreStructure := @Turing.FirstOrder.Relationalization.restoreStructure FilterLanguage
abbrev restoreStructure_relational := @Turing.FirstOrder.Relationalization.restoreStructure_relational FilterLanguage (inferInstance : FilterLanguage.Eq)
abbrev restoreStructure_eq := @Turing.FirstOrder.Relationalization.restoreStructure_eq FilterLanguage (inferInstance : FilterLanguage.Eq)

end Turing.Calibration
