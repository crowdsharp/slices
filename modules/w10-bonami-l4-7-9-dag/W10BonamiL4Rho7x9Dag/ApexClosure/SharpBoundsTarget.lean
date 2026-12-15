/- CrowdSharp Constructive Sub-DAG Sink Module: `W10BonamiL4Rho7x9Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W10BonamiL4Rho7x9Dag building blocks to close summit-w10-bonami-two-point-l4-envelope-7-9
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W10BonamiL4Rho7x9Dag.Specs
import W10BonamiL4Rho7x9Dag.SymmetricQuarticBinomialCollapseAdapter
import W10BonamiL4Rho7x9Dag.BiquadraticDeficitPerfectSquareWitness
import W10BonamiL4Rho7x9Dag.SquaredVariablesSubstitutionAdapter
import W10BonamiL4Rho7x9Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ a b : ℝ,
    ((a + ((7 : ℝ) / (9 : ℝ)) * b) ^ 4 + (a - ((7 : ℝ) / (9 : ℝ)) * b) ^ 4) / 2 ≤ ((4802 : ℝ) / (3713 : ℝ)) * (a ^ 2 + b ^ 2) ^ 2

theorem target_theorem : target_conjecture :=
  W10BonamiL4Rho7x9Dag.ReductionGate.reduction_gate_ok
    W10BonamiL4Rho7x9Dag.SymmetricQuarticBinomialCollapseAdapter.quartic_collapse_ok
    W10BonamiL4Rho7x9Dag.BiquadraticDeficitPerfectSquareWitness.biquad_sq_deficit_ok
    W10BonamiL4Rho7x9Dag.SquaredVariablesSubstitutionAdapter.sq_vars_subst_ok

#print axioms SharpBounds.target_theorem
end SharpBounds
