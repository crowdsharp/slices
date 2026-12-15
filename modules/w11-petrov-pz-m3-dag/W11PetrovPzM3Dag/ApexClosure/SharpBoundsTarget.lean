/- CrowdSharp Constructive Sub-DAG Sink Module: `W11PetrovPzM3Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W11PetrovPzM3Dag building blocks to close summit-w11-petrov-paley-zygmund-anticoncentration-m3
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W11PetrovPzM3Dag.Specs
import W11PetrovPzM3Dag.ShiftedHalfMeanPositiveTailLowerWitness
import W11PetrovPzM3Dag.SubsetWeightedCauchySchwarzWitness
import W11PetrovPzM3Dag.ShiftedSecondMomentQuarterEnvelopeAdapter
import W11PetrovPzM3Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = 1 →
    (∑ i : Fin n, w i * (x i) ^ 2) ≤ (3 : ℝ) →
    ((1 : ℝ) / (9 : ℝ)) ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin n => ((1 : ℝ) / 2) < x i), w i)

example : target_conjecture = W11PetrovPzM3Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W11PetrovPzM3Dag.ReductionGate.reduction_gate_ok
    W11PetrovPzM3Dag.ShiftedHalfMeanPositiveTailLowerWitness.shifted_half_tail_ok
    W11PetrovPzM3Dag.SubsetWeightedCauchySchwarzWitness.subset_weighted_cs_ok
    W11PetrovPzM3Dag.ShiftedSecondMomentQuarterEnvelopeAdapter.shifted_moment_quarter_ok

end SharpBounds

#print axioms SharpBounds.target_theorem
