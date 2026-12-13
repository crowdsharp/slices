import W10BonamiL4Rho4x5Dag.Specs
import W10BonamiL4Rho4x5Dag.SymmetricQuarticBinomialCollapseAdapter
import W10BonamiL4Rho4x5Dag.BiquadraticDeficitPerfectSquareWitness
import W10BonamiL4Rho4x5Dag.SquaredVariablesSubstitutionAdapter
import W10BonamiL4Rho4x5Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ a b : ℝ,
    ((a + ((4 : ℝ) / (5 : ℝ)) * b) ^ 4 + (a - ((4 : ℝ) / (5 : ℝ)) * b) ^ 4) / 2 ≤ ((2048 : ℝ) / (1519 : ℝ)) * (a ^ 2 + b ^ 2) ^ 2

example : target_conjecture = W10BonamiL4Rho4x5Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
W10BonamiL4Rho4x5Dag.ReductionGate.reduction_gate_ok
    W10BonamiL4Rho4x5Dag.SymmetricQuarticBinomialCollapseAdapter.quartic_collapse_ok
    W10BonamiL4Rho4x5Dag.BiquadraticDeficitPerfectSquareWitness.biquad_sq_deficit_ok
    W10BonamiL4Rho4x5Dag.SquaredVariablesSubstitutionAdapter.sq_vars_subst_ok

end SharpBounds
