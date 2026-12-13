import W11DoeblinMarkovS7Dag.Specs
import W11DoeblinMarkovS7Dag.ZeroSumUniformBaselineShiftIdentityAdapter
import W11DoeblinMarkovS7Dag.MinorizedKernelColumnTriangleBoundWitness
import W11DoeblinMarkovS7Dag.ResidualRowSumHalfMassIdentityWitness
import W11DoeblinMarkovS7Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (P : Fin 7 → Fin 7 → ℝ) (u v : Fin 7 → ℝ),
    (∀ i j : Fin 7, ((1 : ℝ) / (14 : ℝ)) ≤ P i j) →
    (∀ i : Fin 7, (∑ j : Fin 7, P i j) = 1) →
    (∑ i : Fin 7, u i) = (∑ i : Fin 7, v i) →
    (∑ j : Fin 7, |∑ i : Fin 7, (u i - v i) * P i j|) ≤ ((1 : ℝ) / 2) * (∑ i : Fin 7, |u i - v i|)

theorem target_theorem : target_conjecture :=
  W11DoeblinMarkovS7Dag.ReductionGate.reduction_gate_ok
    W11DoeblinMarkovS7Dag.ZeroSumUniformBaselineShiftIdentityAdapter.doeblin_shift_id_ok
    W11DoeblinMarkovS7Dag.MinorizedKernelColumnTriangleBoundWitness.minorized_col_tri_ok
    W11DoeblinMarkovS7Dag.ResidualRowSumHalfMassIdentityWitness.residual_row_half_ok

end SharpBounds
