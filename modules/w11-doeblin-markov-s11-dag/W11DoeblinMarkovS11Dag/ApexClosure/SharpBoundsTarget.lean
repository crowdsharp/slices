/- CrowdSharp Constructive Sub-DAG Sink Module: `W11DoeblinMarkovS11Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W11DoeblinMarkovS11Dag building blocks to close summit-w11-doeblin-markov-tv-contraction-states-11
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W11DoeblinMarkovS11Dag.Specs
import W11DoeblinMarkovS11Dag.ZeroSumUniformBaselineShiftIdentityAdapter
import W11DoeblinMarkovS11Dag.MinorizedKernelColumnTriangleBoundWitness
import W11DoeblinMarkovS11Dag.ResidualRowSumHalfMassIdentityWitness
import W11DoeblinMarkovS11Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (P : Fin 11 → Fin 11 → ℝ) (u v : Fin 11 → ℝ),
    (∀ i j : Fin 11, ((1 : ℝ) / (22 : ℝ)) ≤ P i j) →
    (∀ i : Fin 11, (∑ j : Fin 11, P i j) = 1) →
    (∑ i : Fin 11, u i) = (∑ i : Fin 11, v i) →
    (∑ j : Fin 11, |∑ i : Fin 11, (u i - v i) * P i j|) ≤ ((1 : ℝ) / 2) * (∑ i : Fin 11, |u i - v i|)

example : target_conjecture = W11DoeblinMarkovS11Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W11DoeblinMarkovS11Dag.ReductionGate.reduction_gate_ok
    W11DoeblinMarkovS11Dag.ZeroSumUniformBaselineShiftIdentityAdapter.doeblin_shift_id_ok
    W11DoeblinMarkovS11Dag.MinorizedKernelColumnTriangleBoundWitness.minorized_col_tri_ok
    W11DoeblinMarkovS11Dag.ResidualRowSumHalfMassIdentityWitness.residual_row_half_ok

end SharpBounds

#print axioms SharpBounds.target_theorem
