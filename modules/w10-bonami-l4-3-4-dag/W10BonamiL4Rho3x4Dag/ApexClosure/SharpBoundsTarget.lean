/- CrowdSharp Constructive Sub-DAG Sink Module: `W10BonamiL4Rho3x4Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W10BonamiL4Rho3x4Dag building blocks to close summit-w10-bonami-two-point-l4-envelope-3-4
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W10BonamiL4Rho3x4Dag.Specs
import W10BonamiL4Rho3x4Dag.SymmetricQuarticBinomialCollapseAdapter
import W10BonamiL4Rho3x4Dag.BiquadraticDeficitPerfectSquareWitness
import W10BonamiL4Rho3x4Dag.SquaredVariablesSubstitutionAdapter
import W10BonamiL4Rho3x4Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ a b : ℝ,
    ((a + ((3 : ℝ) / (4 : ℝ)) * b) ^ 4 + (a - ((3 : ℝ) / (4 : ℝ)) * b) ^ 4) / 2 ≤ ((648 : ℝ) / (527 : ℝ)) * (a ^ 2 + b ^ 2) ^ 2

theorem target_theorem : target_conjecture :=
  W10BonamiL4Rho3x4Dag.ReductionGate.reduction_gate_ok
    W10BonamiL4Rho3x4Dag.SymmetricQuarticBinomialCollapseAdapter.quartic_collapse_ok
    W10BonamiL4Rho3x4Dag.BiquadraticDeficitPerfectSquareWitness.biquad_sq_deficit_ok
    W10BonamiL4Rho3x4Dag.SquaredVariablesSubstitutionAdapter.sq_vars_subst_ok

#print axioms SharpBounds.target_theorem
end SharpBounds
