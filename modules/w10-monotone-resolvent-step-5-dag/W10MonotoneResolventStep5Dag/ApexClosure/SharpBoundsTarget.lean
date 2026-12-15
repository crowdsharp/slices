import W10MonotoneResolventStep5Dag.Specs
import W10MonotoneResolventStep5Dag.ResolventResidualExactSosIdentityAdapter
import W10MonotoneResolventStep5Dag.SumOfSquaresNonnegativityWitness
import W10MonotoneResolventStep5Dag.InverseSquareScalingDivisionAdapter
import W10MonotoneResolventStep5Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (d : ℕ) (a b : Fin d → ℝ),
    (5 : ℝ) * (∑ i : Fin d, (a i) ^ 2) ≤ (∑ i : Fin d, a i * b i) →
    (∑ i : Fin d, (a i) ^ 2) ≤ ((1 : ℝ) / (36 : ℝ)) * (∑ i : Fin d, (a i + b i) ^ 2)

example : target_conjecture = W10MonotoneResolventStep5Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10MonotoneResolventStep5Dag.ReductionGate.reduction_gate_ok
    W10MonotoneResolventStep5Dag.ResolventResidualExactSosIdentityAdapter.resolvent_sos_id_ok
    W10MonotoneResolventStep5Dag.SumOfSquaresNonnegativityWitness.sos_nonneg_ok
    W10MonotoneResolventStep5Dag.InverseSquareScalingDivisionAdapter.inv_sq_div_ok

end SharpBounds
