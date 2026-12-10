module
public import Turing.Calibration.Interpretation.RelationalLanguage
public import Turing.FirstOrder.Relationalization.Formulas
@[expose] public section

namespace Turing.Calibration

abbrev argumentGraphs := @Turing.FirstOrder.Relationalization.argumentGraphs FilterLanguage
abbrev termGraph := @Turing.FirstOrder.Relationalization.termGraph FilterLanguage (inferInstance : FilterLanguage.Eq)
abbrev graphAtom := @Turing.FirstOrder.Relationalization.graphAtom FilterLanguage (inferInstance : FilterLanguage.Eq)
abbrev graphFormula := @Turing.FirstOrder.Relationalization.graphFormula FilterLanguage (inferInstance : FilterLanguage.Eq)
abbrev argumentGraphs_eval := @Turing.FirstOrder.Relationalization.argumentGraphs_eval FilterLanguage (inferInstance : FilterLanguage.Eq)
abbrev termGraph_eval := @Turing.FirstOrder.Relationalization.termGraph_eval FilterLanguage (inferInstance : FilterLanguage.Eq)
abbrev graphAtom_eval := @Turing.FirstOrder.Relationalization.graphAtom_eval FilterLanguage (inferInstance : FilterLanguage.Eq)
abbrev graphFormula_eval := @Turing.FirstOrder.Relationalization.graphFormula_eval FilterLanguage (inferInstance : FilterLanguage.Eq)

end Turing.Calibration
