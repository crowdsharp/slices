/- CrowdSharp Constructive Sub-DAG Sink Module: `CountMinSketchDag.ApexClosure`
   Role: Top-level .olean assembly sink importing CountMinSketchDag building blocks to close summit-count-min-misra-gries-streaming
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import CountMinSketchDag.Specs
import CountMinSketchDag.PointwiseNoUnderestimationWitness
import CountMinSketchDag.ExpectedCollisionDoubleSumWitness
import CountMinSketchDag.StrictFiniteMarkovHalfRowsAdapter
import CountMinSketchDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (U S B : ℕ) (H : Fin S → Fin U → Fin B) (f : Fin U → ℝ) (i : Fin U),
    1 ≤ S → 1 ≤ B →
    (∀ j : Fin U, 0 ≤ f j) →
    (∀ j : Fin U, j ≠ i → B * ((Finset.univ.filter (fun s : Fin S => H s j = H s i)).card) ≤ S) →
    (∀ s : Fin S, f i ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin U => H s j = H s i), f j) ∧
    2 * ((Finset.univ.filter (fun s : Fin S =>
      f i + (2 * ∑ j : Fin U, f j) / (B : ℝ) <
        ∑ j ∈ Finset.univ.filter (fun j : Fin U => H s j = H s i), f j)).card) ≤ S

theorem target_theorem : target_conjecture :=
  CountMinSketchDag.ReductionGate.reduction_gate_ok
    CountMinSketchDag.PointwiseNoUnderestimationWitness.pointwise_no_underest_ok
    CountMinSketchDag.ExpectedCollisionDoubleSumWitness.expected_collision_sum_ok
    CountMinSketchDag.StrictFiniteMarkovHalfRowsAdapter.strict_markov_half_rows_ok

#print axioms target_theorem

end SharpBounds
