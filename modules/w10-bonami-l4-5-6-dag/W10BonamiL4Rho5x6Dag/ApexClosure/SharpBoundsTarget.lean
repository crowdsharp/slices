import W10BonamiL4Rho5x6Dag.Specs
import W10BonamiL4Rho5x6Dag.SymmetricQuarticBinomialCollapseAdapter
import W10BonamiL4Rho5x6Dag.BiquadraticDeficitPerfectSquareWitness
import W10BonamiL4Rho5x6Dag.SquaredVariablesSubstitutionAdapter
import W10BonamiL4Rho5x6Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ a b : ℝ,
    ((a + ((5 : ℝ) / (6 : ℝ)) * b) ^ 4 + (a - ((5 : ℝ) / (6 : ℝ)) * b) ^ 4) / 2 ≤ ((5000 : ℝ) / (3479 : ℝ)) * (a ^ 2 + b ^ 2) ^ 2

example : target_conjecture = W10BonamiL4Rho5x6Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
W10BonamiL4Rho5x6Dag.ReductionGate.reduction_gate_ok
    W10BonamiL4Rho5x6Dag.SymmetricQuarticBinomialCollapseAdapter.quartic_collapse_ok
    W10BonamiL4Rho5x6Dag.BiquadraticDeficitPerfectSquareWitness.biquad_sq_deficit_ok
    W10BonamiL4Rho5x6Dag.SquaredVariablesSubstitutionAdapter.sq_vars_subst_ok

end SharpBounds
