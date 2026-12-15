import W11DoeblinMarkovS10Dag.Specs
import W11DoeblinMarkovS10Dag.ZeroSumUniformBaselineShiftIdentityAdapter
import W11DoeblinMarkovS10Dag.MinorizedKernelColumnTriangleBoundWitness
import W11DoeblinMarkovS10Dag.ResidualRowSumHalfMassIdentityWitness
import W11DoeblinMarkovS10Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (P : Fin 10 → Fin 10 → ℝ) (u v : Fin 10 → ℝ),
    (∀ i j : Fin 10, ((1 : ℝ) / (20 : ℝ)) ≤ P i j) →
    (∀ i : Fin 10, (∑ j : Fin 10, P i j) = 1) →
    (∑ i : Fin 10, u i) = (∑ i : Fin 10, v i) →
    (∑ j : Fin 10, |∑ i : Fin 10, (u i - v i) * P i j|) ≤ ((1 : ℝ) / 2) * (∑ i : Fin 10, |u i - v i|)

theorem target_theorem : target_conjecture :=
  W11DoeblinMarkovS10Dag.ReductionGate.reduction_gate_ok
    W11DoeblinMarkovS10Dag.ZeroSumUniformBaselineShiftIdentityAdapter.doeblin_shift_id_ok
    W11DoeblinMarkovS10Dag.MinorizedKernelColumnTriangleBoundWitness.minorized_col_tri_ok
    W11DoeblinMarkovS10Dag.ResidualRowSumHalfMassIdentityWitness.residual_row_half_ok

end SharpBounds
