import W10MonotoneResolventStep10Dag.Specs
import W10MonotoneResolventStep10Dag.ResolventResidualExactSosIdentityAdapter
import W10MonotoneResolventStep10Dag.SumOfSquaresNonnegativityWitness
import W10MonotoneResolventStep10Dag.InverseSquareScalingDivisionAdapter
import W10MonotoneResolventStep10Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (d : ℕ) (a b : Fin d → ℝ),
    (10 : ℝ) * (∑ i : Fin d, (a i) ^ 2) ≤ (∑ i : Fin d, a i * b i) →
    (∑ i : Fin d, (a i) ^ 2) ≤ ((1 : ℝ) / (121 : ℝ)) * (∑ i : Fin d, (a i + b i) ^ 2)

example : target_conjecture = W10MonotoneResolventStep10Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10MonotoneResolventStep10Dag.ReductionGate.reduction_gate_ok
    W10MonotoneResolventStep10Dag.ResolventResidualExactSosIdentityAdapter.resolvent_sos_id_ok
    W10MonotoneResolventStep10Dag.SumOfSquaresNonnegativityWitness.sos_nonneg_ok
    W10MonotoneResolventStep10Dag.InverseSquareScalingDivisionAdapter.inv_sq_div_ok

end SharpBounds
