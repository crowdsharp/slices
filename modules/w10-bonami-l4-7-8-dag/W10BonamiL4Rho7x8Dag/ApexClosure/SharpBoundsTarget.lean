import W10BonamiL4Rho7x8Dag.Specs
import W10BonamiL4Rho7x8Dag.SymmetricQuarticBinomialCollapseAdapter
import W10BonamiL4Rho7x8Dag.BiquadraticDeficitPerfectSquareWitness
import W10BonamiL4Rho7x8Dag.SquaredVariablesSubstitutionAdapter
import W10BonamiL4Rho7x8Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ a b : ℝ,
    ((a + ((7 : ℝ) / (8 : ℝ)) * b) ^ 4 + (a - ((7 : ℝ) / (8 : ℝ)) * b) ^ 4) / 2 ≤ ((19208 : ℝ) / (12319 : ℝ)) * (a ^ 2 + b ^ 2) ^ 2

example : target_conjecture = W10BonamiL4Rho7x8Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
W10BonamiL4Rho7x8Dag.ReductionGate.reduction_gate_ok
    W10BonamiL4Rho7x8Dag.SymmetricQuarticBinomialCollapseAdapter.quartic_collapse_ok
    W10BonamiL4Rho7x8Dag.BiquadraticDeficitPerfectSquareWitness.biquad_sq_deficit_ok
    W10BonamiL4Rho7x8Dag.SquaredVariablesSubstitutionAdapter.sq_vars_subst_ok

end SharpBounds
