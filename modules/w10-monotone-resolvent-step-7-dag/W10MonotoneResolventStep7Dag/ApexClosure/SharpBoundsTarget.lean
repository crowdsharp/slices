import W10MonotoneResolventStep7Dag.Specs
import W10MonotoneResolventStep7Dag.ResolventResidualExactSosIdentityAdapter
import W10MonotoneResolventStep7Dag.SumOfSquaresNonnegativityWitness
import W10MonotoneResolventStep7Dag.InverseSquareScalingDivisionAdapter
import W10MonotoneResolventStep7Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (d : ℕ) (a b : Fin d → ℝ),
    (7 : ℝ) * (∑ i : Fin d, (a i) ^ 2) ≤ (∑ i : Fin d, a i * b i) →
    (∑ i : Fin d, (a i) ^ 2) ≤ ((1 : ℝ) / (64 : ℝ)) * (∑ i : Fin d, (a i + b i) ^ 2)

example : target_conjecture = W10MonotoneResolventStep7Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10MonotoneResolventStep7Dag.ReductionGate.reduction_gate_ok
    W10MonotoneResolventStep7Dag.ResolventResidualExactSosIdentityAdapter.resolvent_sos_id_ok
    W10MonotoneResolventStep7Dag.SumOfSquaresNonnegativityWitness.sos_nonneg_ok
    W10MonotoneResolventStep7Dag.InverseSquareScalingDivisionAdapter.inv_sq_div_ok

end SharpBounds
