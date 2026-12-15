import W10MonotoneResolventStep8Dag.Specs
import W10MonotoneResolventStep8Dag.ResolventResidualExactSosIdentityAdapter
import W10MonotoneResolventStep8Dag.SumOfSquaresNonnegativityWitness
import W10MonotoneResolventStep8Dag.InverseSquareScalingDivisionAdapter
import W10MonotoneResolventStep8Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (d : ℕ) (a b : Fin d → ℝ),
    (8 : ℝ) * (∑ i : Fin d, (a i) ^ 2) ≤ (∑ i : Fin d, a i * b i) →
    (∑ i : Fin d, (a i) ^ 2) ≤ ((1 : ℝ) / (81 : ℝ)) * (∑ i : Fin d, (a i + b i) ^ 2)

example : target_conjecture = W10MonotoneResolventStep8Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10MonotoneResolventStep8Dag.ReductionGate.reduction_gate_ok
    W10MonotoneResolventStep8Dag.ResolventResidualExactSosIdentityAdapter.resolvent_sos_id_ok
    W10MonotoneResolventStep8Dag.SumOfSquaresNonnegativityWitness.sos_nonneg_ok
    W10MonotoneResolventStep8Dag.InverseSquareScalingDivisionAdapter.inv_sq_div_ok

end SharpBounds
