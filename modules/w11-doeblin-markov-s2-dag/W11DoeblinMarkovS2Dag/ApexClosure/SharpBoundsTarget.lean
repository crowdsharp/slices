import W11DoeblinMarkovS2Dag.Specs
import W11DoeblinMarkovS2Dag.ZeroSumUniformBaselineShiftIdentityAdapter
import W11DoeblinMarkovS2Dag.MinorizedKernelColumnTriangleBoundWitness
import W11DoeblinMarkovS2Dag.ResidualRowSumHalfMassIdentityWitness
import W11DoeblinMarkovS2Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (P : Fin 2 → Fin 2 → ℝ) (u v : Fin 2 → ℝ),
    (∀ i j : Fin 2, ((1 : ℝ) / (4 : ℝ)) ≤ P i j) →
    (∀ i : Fin 2, (∑ j : Fin 2, P i j) = 1) →
    (∑ i : Fin 2, u i) = (∑ i : Fin 2, v i) →
    (∑ j : Fin 2, |∑ i : Fin 2, (u i - v i) * P i j|) ≤ ((1 : ℝ) / 2) * (∑ i : Fin 2, |u i - v i|)

theorem target_theorem : target_conjecture :=
  W11DoeblinMarkovS2Dag.ReductionGate.reduction_gate_ok
    W11DoeblinMarkovS2Dag.ZeroSumUniformBaselineShiftIdentityAdapter.doeblin_shift_id_ok
    W11DoeblinMarkovS2Dag.MinorizedKernelColumnTriangleBoundWitness.minorized_col_tri_ok
    W11DoeblinMarkovS2Dag.ResidualRowSumHalfMassIdentityWitness.residual_row_half_ok

end SharpBounds
