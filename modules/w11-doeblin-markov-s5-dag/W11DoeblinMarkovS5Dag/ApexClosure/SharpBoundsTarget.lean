/- CrowdSharp Constructive Sub-DAG Sink Module: `W11DoeblinMarkovS5Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W11DoeblinMarkovS5Dag building blocks to close summit-w11-doeblin-markov-tv-contraction-states-5
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W11DoeblinMarkovS5Dag.Specs
import W11DoeblinMarkovS5Dag.ZeroSumUniformBaselineShiftIdentityAdapter
import W11DoeblinMarkovS5Dag.MinorizedKernelColumnTriangleBoundWitness
import W11DoeblinMarkovS5Dag.ResidualRowSumHalfMassIdentityWitness
import W11DoeblinMarkovS5Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (P : Fin 5 → Fin 5 → ℝ) (u v : Fin 5 → ℝ),
    (∀ i j : Fin 5, ((1 : ℝ) / (10 : ℝ)) ≤ P i j) →
    (∀ i : Fin 5, (∑ j : Fin 5, P i j) = 1) →
    (∑ i : Fin 5, u i) = (∑ i : Fin 5, v i) →
    (∑ j : Fin 5, |∑ i : Fin 5, (u i - v i) * P i j|) ≤ ((1 : ℝ) / 2) * (∑ i : Fin 5, |u i - v i|)

example : target_conjecture = W11DoeblinMarkovS5Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W11DoeblinMarkovS5Dag.ReductionGate.reduction_gate_ok
    W11DoeblinMarkovS5Dag.ZeroSumUniformBaselineShiftIdentityAdapter.doeblin_shift_id_ok
    W11DoeblinMarkovS5Dag.MinorizedKernelColumnTriangleBoundWitness.minorized_col_tri_ok
    W11DoeblinMarkovS5Dag.ResidualRowSumHalfMassIdentityWitness.residual_row_half_ok

end SharpBounds

#print axioms SharpBounds.target_theorem
