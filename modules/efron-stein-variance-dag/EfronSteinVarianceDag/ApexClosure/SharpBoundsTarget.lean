/- CrowdSharp Constructive Sub-DAG Sink Module: `EfronSteinVarianceDag.ApexClosure`
   Role: Top-level .olean assembly sink importing EfronSteinVarianceDag building blocks to close summit-efron-stein-jackknife-variance
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import EfronSteinVarianceDag.Specs
import EfronSteinVarianceDag.SingleBitQuarterSquareIdentityAdapter
import EfronSteinVarianceDag.HypercubeEfronSteinJackknifeWitness
import EfronSteinVarianceDag.PointwiseDifferenceSquareCapAdapter
import EfronSteinVarianceDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ) (c : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ c i) →
    (∀ (x : Fin n → Bool) (i : Fin n),
      |f x - f (Function.update x i (!x i))| ≤ c i) →
    (((1 : ℝ) / ((2 : ℝ) ^ n)) * ∑ x : Fin n → Bool, (f x) ^ 2) -
      ((((1 : ℝ) / ((2 : ℝ) ^ n)) * ∑ x : Fin n → Bool, f x) ^ 2) ≤
      (1 / 4 : ℝ) * ∑ i : Fin n, (c i) ^ 2

theorem target_theorem : target_conjecture :=
  EfronSteinVarianceDag.ReductionGate.reduction_gate_ok
    EfronSteinVarianceDag.HypercubeEfronSteinJackknifeWitness.hypercube_efron_stein_ok
    EfronSteinVarianceDag.PointwiseDifferenceSquareCapAdapter.pointwise_diff_sq_cap_ok

#print axioms SharpBounds.target_theorem
end SharpBounds
