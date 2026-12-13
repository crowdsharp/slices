import W11DoeblinMarkovS4Dag.Specs
import W11DoeblinMarkovS4Dag.ZeroSumUniformBaselineShiftIdentityAdapter
import W11DoeblinMarkovS4Dag.MinorizedKernelColumnTriangleBoundWitness
import W11DoeblinMarkovS4Dag.ResidualRowSumHalfMassIdentityWitness
import W11DoeblinMarkovS4Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (P : Fin 4 → Fin 4 → ℝ) (u v : Fin 4 → ℝ),
    (∀ i j : Fin 4, ((1 : ℝ) / (8 : ℝ)) ≤ P i j) →
    (∀ i : Fin 4, (∑ j : Fin 4, P i j) = 1) →
    (∑ i : Fin 4, u i) = (∑ i : Fin 4, v i) →
    (∑ j : Fin 4, |∑ i : Fin 4, (u i - v i) * P i j|) ≤ ((1 : ℝ) / 2) * (∑ i : Fin 4, |u i - v i|)

theorem target_theorem : target_conjecture :=
  W11DoeblinMarkovS4Dag.ReductionGate.reduction_gate_ok
    W11DoeblinMarkovS4Dag.ZeroSumUniformBaselineShiftIdentityAdapter.doeblin_shift_id_ok
    W11DoeblinMarkovS4Dag.MinorizedKernelColumnTriangleBoundWitness.minorized_col_tri_ok
    W11DoeblinMarkovS4Dag.ResidualRowSumHalfMassIdentityWitness.residual_row_half_ok

end SharpBounds
