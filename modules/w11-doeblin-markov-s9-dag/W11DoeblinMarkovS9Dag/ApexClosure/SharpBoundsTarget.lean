import W11DoeblinMarkovS9Dag.Specs
import W11DoeblinMarkovS9Dag.ZeroSumUniformBaselineShiftIdentityAdapter
import W11DoeblinMarkovS9Dag.MinorizedKernelColumnTriangleBoundWitness
import W11DoeblinMarkovS9Dag.ResidualRowSumHalfMassIdentityWitness
import W11DoeblinMarkovS9Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (P : Fin 9 → Fin 9 → ℝ) (u v : Fin 9 → ℝ),
    (∀ i j : Fin 9, ((1 : ℝ) / (18 : ℝ)) ≤ P i j) →
    (∀ i : Fin 9, (∑ j : Fin 9, P i j) = 1) →
    (∑ i : Fin 9, u i) = (∑ i : Fin 9, v i) →
    (∑ j : Fin 9, |∑ i : Fin 9, (u i - v i) * P i j|) ≤ ((1 : ℝ) / 2) * (∑ i : Fin 9, |u i - v i|)

theorem target_theorem : target_conjecture :=
  W11DoeblinMarkovS9Dag.ReductionGate.reduction_gate_ok
    W11DoeblinMarkovS9Dag.ZeroSumUniformBaselineShiftIdentityAdapter.doeblin_shift_id_ok
    W11DoeblinMarkovS9Dag.MinorizedKernelColumnTriangleBoundWitness.minorized_col_tri_ok
    W11DoeblinMarkovS9Dag.ResidualRowSumHalfMassIdentityWitness.residual_row_half_ok

end SharpBounds
