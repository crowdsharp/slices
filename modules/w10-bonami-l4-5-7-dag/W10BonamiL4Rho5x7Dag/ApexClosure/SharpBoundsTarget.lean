import W10BonamiL4Rho5x7Dag.Specs
import W10BonamiL4Rho5x7Dag.SymmetricQuarticBinomialCollapseAdapter
import W10BonamiL4Rho5x7Dag.BiquadraticDeficitPerfectSquareWitness
import W10BonamiL4Rho5x7Dag.SquaredVariablesSubstitutionAdapter
import W10BonamiL4Rho5x7Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ a b : ℝ,
    ((a + ((5 : ℝ) / (7 : ℝ)) * b) ^ 4 + (a - ((5 : ℝ) / (7 : ℝ)) * b) ^ 4) / 2 ≤ ((1250 : ℝ) / (1081 : ℝ)) * (a ^ 2 + b ^ 2) ^ 2

example : target_conjecture = W10BonamiL4Rho5x7Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
W10BonamiL4Rho5x7Dag.ReductionGate.reduction_gate_ok
    W10BonamiL4Rho5x7Dag.SymmetricQuarticBinomialCollapseAdapter.quartic_collapse_ok
    W10BonamiL4Rho5x7Dag.BiquadraticDeficitPerfectSquareWitness.biquad_sq_deficit_ok
    W10BonamiL4Rho5x7Dag.SquaredVariablesSubstitutionAdapter.sq_vars_subst_ok

end SharpBounds
