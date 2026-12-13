import W10BonamiL4Rho2x3Dag.Specs
import W10BonamiL4Rho2x3Dag.SymmetricQuarticBinomialCollapseAdapter
import W10BonamiL4Rho2x3Dag.BiquadraticDeficitPerfectSquareWitness
import W10BonamiL4Rho2x3Dag.SquaredVariablesSubstitutionAdapter
import W10BonamiL4Rho2x3Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ a b : ℝ,
    ((a + ((2 : ℝ) / (3 : ℝ)) * b) ^ 4 + (a - ((2 : ℝ) / (3 : ℝ)) * b) ^ 4) / 2 ≤ ((128 : ℝ) / (119 : ℝ)) * (a ^ 2 + b ^ 2) ^ 2

example : target_conjecture = W10BonamiL4Rho2x3Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
W10BonamiL4Rho2x3Dag.ReductionGate.reduction_gate_ok
    W10BonamiL4Rho2x3Dag.SymmetricQuarticBinomialCollapseAdapter.quartic_collapse_ok
    W10BonamiL4Rho2x3Dag.BiquadraticDeficitPerfectSquareWitness.biquad_sq_deficit_ok
    W10BonamiL4Rho2x3Dag.SquaredVariablesSubstitutionAdapter.sq_vars_subst_ok

end SharpBounds
