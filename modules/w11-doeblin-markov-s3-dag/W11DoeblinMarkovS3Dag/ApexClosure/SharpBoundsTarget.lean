import W11DoeblinMarkovS3Dag.Specs
import W11DoeblinMarkovS3Dag.ZeroSumUniformBaselineShiftIdentityAdapter
import W11DoeblinMarkovS3Dag.MinorizedKernelColumnTriangleBoundWitness
import W11DoeblinMarkovS3Dag.ResidualRowSumHalfMassIdentityWitness
import W11DoeblinMarkovS3Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (P : Fin 3 → Fin 3 → ℝ) (u v : Fin 3 → ℝ),
    (∀ i j : Fin 3, ((1 : ℝ) / (6 : ℝ)) ≤ P i j) →
    (∀ i : Fin 3, (∑ j : Fin 3, P i j) = 1) →
    (∑ i : Fin 3, u i) = (∑ i : Fin 3, v i) →
    (∑ j : Fin 3, |∑ i : Fin 3, (u i - v i) * P i j|) ≤ ((1 : ℝ) / 2) * (∑ i : Fin 3, |u i - v i|)

theorem target_theorem : target_conjecture :=
  W11DoeblinMarkovS3Dag.ReductionGate.reduction_gate_ok
    W11DoeblinMarkovS3Dag.ZeroSumUniformBaselineShiftIdentityAdapter.doeblin_shift_id_ok
    W11DoeblinMarkovS3Dag.MinorizedKernelColumnTriangleBoundWitness.minorized_col_tri_ok
    W11DoeblinMarkovS3Dag.ResidualRowSumHalfMassIdentityWitness.residual_row_half_ok

end SharpBounds
