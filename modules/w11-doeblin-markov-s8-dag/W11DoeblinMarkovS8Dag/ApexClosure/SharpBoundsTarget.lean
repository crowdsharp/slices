/- CrowdSharp Constructive Sub-DAG Sink Module: `W11DoeblinMarkovS8Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W11DoeblinMarkovS8Dag building blocks to close summit-w11-doeblin-markov-tv-contraction-states-8
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W11DoeblinMarkovS8Dag.Specs
import W11DoeblinMarkovS8Dag.ZeroSumUniformBaselineShiftIdentityAdapter
import W11DoeblinMarkovS8Dag.MinorizedKernelColumnTriangleBoundWitness
import W11DoeblinMarkovS8Dag.ResidualRowSumHalfMassIdentityWitness
import W11DoeblinMarkovS8Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (P : Fin 8 → Fin 8 → ℝ) (u v : Fin 8 → ℝ),
    (∀ i j : Fin 8, ((1 : ℝ) / (16 : ℝ)) ≤ P i j) →
    (∀ i : Fin 8, (∑ j : Fin 8, P i j) = 1) →
    (∑ i : Fin 8, u i) = (∑ i : Fin 8, v i) →
    (∑ j : Fin 8, |∑ i : Fin 8, (u i - v i) * P i j|) ≤ ((1 : ℝ) / 2) * (∑ i : Fin 8, |u i - v i|)

example : target_conjecture = W11DoeblinMarkovS8Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W11DoeblinMarkovS8Dag.ReductionGate.reduction_gate_ok
    W11DoeblinMarkovS8Dag.ZeroSumUniformBaselineShiftIdentityAdapter.doeblin_shift_id_ok
    W11DoeblinMarkovS8Dag.MinorizedKernelColumnTriangleBoundWitness.minorized_col_tri_ok
    W11DoeblinMarkovS8Dag.ResidualRowSumHalfMassIdentityWitness.residual_row_half_ok

end SharpBounds

#print axioms SharpBounds.target_theorem
