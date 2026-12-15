import W10MonotoneResolventStep9Dag.Specs
import W10MonotoneResolventStep9Dag.ResolventResidualExactSosIdentityAdapter
import W10MonotoneResolventStep9Dag.SumOfSquaresNonnegativityWitness
import W10MonotoneResolventStep9Dag.InverseSquareScalingDivisionAdapter
import W10MonotoneResolventStep9Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (d : ℕ) (a b : Fin d → ℝ),
    (9 : ℝ) * (∑ i : Fin d, (a i) ^ 2) ≤ (∑ i : Fin d, a i * b i) →
    (∑ i : Fin d, (a i) ^ 2) ≤ ((1 : ℝ) / (100 : ℝ)) * (∑ i : Fin d, (a i + b i) ^ 2)

example : target_conjecture = W10MonotoneResolventStep9Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10MonotoneResolventStep9Dag.ReductionGate.reduction_gate_ok
    W10MonotoneResolventStep9Dag.ResolventResidualExactSosIdentityAdapter.resolvent_sos_id_ok
    W10MonotoneResolventStep9Dag.SumOfSquaresNonnegativityWitness.sos_nonneg_ok
    W10MonotoneResolventStep9Dag.InverseSquareScalingDivisionAdapter.inv_sq_div_ok

end SharpBounds
