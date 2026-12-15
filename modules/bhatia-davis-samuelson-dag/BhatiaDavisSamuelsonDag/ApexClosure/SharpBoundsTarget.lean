/- CrowdSharp Constructive Sub-DAG Sink Module: `BhatiaDavisSamuelsonDag.ApexClosure`
   Role: Top-level .olean assembly sink importing BhatiaDavisSamuelsonDag building blocks to close summit-bhatia-davis-samuelson-variance-envelope
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import BhatiaDavisSamuelsonDag.Specs
import BhatiaDavisSamuelsonDag.BhatiaDavisVarianceEnvelopeWitness
import BhatiaDavisSamuelsonDag.CenteredSampleResidualZeroSumAdapter
import BhatiaDavisSamuelsonDag.SamuelsonSampleOutlierBoundWitness
import BhatiaDavisSamuelsonDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  (∀ (n : ℕ) (p X : Fin n → ℝ) (m M : ℝ),
    (∀ i : Fin n, 0 ≤ p i ∧ m ≤ X i ∧ X i ≤ M) →
    (∑ i : Fin n, p i = 1) →
    let μ := ∑ i : Fin n, p i * X i
    (∑ i : Fin n, p i * ((X i - μ) ^ 2)) ≤ (M - μ) * (μ - m)) ∧
  (∀ (n : ℕ) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)),
    let xbar := (∑ j : Fin (n + 1), x j) / ((n + 1 : ℕ) : ℝ)
    ((x i - xbar) ^ 2) ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * (∑ j : Fin (n + 1), ((x j - xbar) ^ 2)))

theorem target_theorem : target_conjecture :=
  BhatiaDavisSamuelsonDag.ReductionGate.reduction_gate_ok
    BhatiaDavisSamuelsonDag.BhatiaDavisVarianceEnvelopeWitness.bhatia_davis_var_ok
    BhatiaDavisSamuelsonDag.SamuelsonSampleOutlierBoundWitness.samuelson_outlier_ok

#print axioms SharpBounds.target_theorem
end SharpBounds
