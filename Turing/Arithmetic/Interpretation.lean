module
public import Turing.Arithmetic.Interpretation.StandardSemantics
public import Turing.Arithmetic.Interpretation.StandardSyntax

/-! Relational interpretation of arithmetic. Supply the target-language
templates in `Interp` and a reading of their graphs in `DomainReads`.
The theorem `eval_Jx_onDomain` transfers evaluation with assignments in
the chosen subtype. When the domain is the entire target, `Reads` and
`eval_Jx` give the total-domain specialization. -/
