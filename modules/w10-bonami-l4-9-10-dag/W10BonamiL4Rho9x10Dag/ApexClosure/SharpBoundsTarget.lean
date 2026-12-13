import W10BonamiL4Rho9x10Dag.Specs
import W10BonamiL4Rho9x10Dag.SymmetricQuarticBinomialCollapseAdapter
import W10BonamiL4Rho9x10Dag.BiquadraticDeficitPerfectSquareWitness
import W10BonamiL4Rho9x10Dag.SquaredVariablesSubstitutionAdapter
import W10BonamiL4Rho9x10Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ a b : ℝ,
    ((a + ((9 : ℝ) / (10 : ℝ)) * b) ^ 4 + (a - ((9 : ℝ) / (10 : ℝ)) * b) ^ 4) / 2 ≤ ((52488 : ℝ) / (32039 : ℝ)) * (a ^ 2 + b ^ 2) ^ 2

example : target_conjecture = W10BonamiL4Rho9x10Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10BonamiL4Rho9x10Dag.ReductionGate.reduction_gate_ok
    W10BonamiL4Rho9x10Dag.SymmetricQuarticBinomialCollapseAdapter.quartic_collapse_ok
    W10BonamiL4Rho9x10Dag.BiquadraticDeficitPerfectSquareWitness.biquad_sq_deficit_ok
    W10BonamiL4Rho9x10Dag.SquaredVariablesSubstitutionAdapter.sq_vars_subst_ok

end SharpBounds
