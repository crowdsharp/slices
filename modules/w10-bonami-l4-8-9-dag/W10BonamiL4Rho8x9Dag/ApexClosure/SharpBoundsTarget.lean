import W10BonamiL4Rho8x9Dag.Specs
import W10BonamiL4Rho8x9Dag.SymmetricQuarticBinomialCollapseAdapter
import W10BonamiL4Rho8x9Dag.BiquadraticDeficitPerfectSquareWitness
import W10BonamiL4Rho8x9Dag.SquaredVariablesSubstitutionAdapter
import W10BonamiL4Rho8x9Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ a b : ℝ,
    ((a + ((8 : ℝ) / (9 : ℝ)) * b) ^ 4 + (a - ((8 : ℝ) / (9 : ℝ)) * b) ^ 4) / 2 ≤ ((32768 : ℝ) / (20447 : ℝ)) * (a ^ 2 + b ^ 2) ^ 2

example : target_conjecture = W10BonamiL4Rho8x9Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10BonamiL4Rho8x9Dag.ReductionGate.reduction_gate_ok
    W10BonamiL4Rho8x9Dag.SymmetricQuarticBinomialCollapseAdapter.quartic_collapse_ok
    W10BonamiL4Rho8x9Dag.BiquadraticDeficitPerfectSquareWitness.biquad_sq_deficit_ok
    W10BonamiL4Rho8x9Dag.SquaredVariablesSubstitutionAdapter.sq_vars_subst_ok

end SharpBounds
