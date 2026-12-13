/- CrowdSharp Constructive Sub-DAG Sink Module: `W11DoeblinMarkovS6Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W11DoeblinMarkovS6Dag building blocks to close summit-w11-doeblin-markov-tv-contraction-states-6
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W11DoeblinMarkovS6Dag.Specs
import W11DoeblinMarkovS6Dag.ZeroSumUniformBaselineShiftIdentityAdapter
import W11DoeblinMarkovS6Dag.MinorizedKernelColumnTriangleBoundWitness
import W11DoeblinMarkovS6Dag.ResidualRowSumHalfMassIdentityWitness
import W11DoeblinMarkovS6Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (P : Fin 6 → Fin 6 → ℝ) (u v : Fin 6 → ℝ),
    (∀ i j : Fin 6, ((1 : ℝ) / (12 : ℝ)) ≤ P i j) →
    (∀ i : Fin 6, (∑ j : Fin 6, P i j) = 1) →
    (∑ i : Fin 6, u i) = (∑ i : Fin 6, v i) →
    (∑ j : Fin 6, |∑ i : Fin 6, (u i - v i) * P i j|) ≤ ((1 : ℝ) / 2) * (∑ i : Fin 6, |u i - v i|)

example : target_conjecture = W11DoeblinMarkovS6Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W11DoeblinMarkovS6Dag.ReductionGate.reduction_gate_ok
    W11DoeblinMarkovS6Dag.ZeroSumUniformBaselineShiftIdentityAdapter.doeblin_shift_id_ok
    W11DoeblinMarkovS6Dag.MinorizedKernelColumnTriangleBoundWitness.minorized_col_tri_ok
    W11DoeblinMarkovS6Dag.ResidualRowSumHalfMassIdentityWitness.residual_row_half_ok

end SharpBounds

#print axioms SharpBounds.target_theorem
