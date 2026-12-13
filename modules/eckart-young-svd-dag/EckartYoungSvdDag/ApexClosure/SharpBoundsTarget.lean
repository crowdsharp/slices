/- CrowdSharp Constructive Sub-DAG Sink Module: `EckartYoungSvdDag.ApexClosure`
   Role: Top-level .olean assembly sink importing EckartYoungSvdDag building blocks to close summit-eckart-young-low-rank-svd
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import EckartYoungSvdDag.Specs
import EckartYoungSvdDag.OrthonormalLeverageScoreBoundsWitness
import EckartYoungSvdDag.OrthogonalProjectionFrobeniusLowerWitness
import EckartYoungSvdDag.MonotoneTailSumVariationalLowerWitness
import EckartYoungSvdDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n k : ℕ) (σ : Fin n → ℝ) (U V : Fin n → Fin k → ℝ),
    k ≤ n →
    (∀ i : Fin n, 0 ≤ σ i) →
    (∀ i j : Fin n, i ≤ j → σ j ≤ σ i) →
    (∀ r s : Fin k, (∑ i : Fin n, U i r * U i s) = (if r = s then 1 else 0)) →
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), (σ i) ^ 2) ≤
      ∑ i : Fin n, ∑ j : Fin n, ((if i = j then σ i else 0) - ∑ r : Fin k, U i r * V j r) ^ 2

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `EckartYoungSvdDag.*` modules:
theorem target_theorem : target_conjecture :=
  EckartYoungSvdDag.ReductionGate.reduction_gate_ok
    EckartYoungSvdDag.OrthonormalLeverageScoreBoundsWitness.orthonormal_leverage_ok
    EckartYoungSvdDag.OrthogonalProjectionFrobeniusLowerWitness.orth_proj_frob_lower_ok
    EckartYoungSvdDag.MonotoneTailSumVariationalLowerWitness.monotone_tail_var_ok

#print axioms target_theorem

end SharpBounds
