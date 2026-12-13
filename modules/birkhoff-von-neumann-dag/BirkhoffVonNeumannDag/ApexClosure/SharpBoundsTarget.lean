/- CrowdSharp Constructive Sub-DAG Sink Module: `BirkhoffVonNeumannDag.ApexClosure`
   Role: Top-level .olean assembly sink importing BirkhoffVonNeumannDag building blocks to close summit-birkhoff-von-neumann-doubly-stochastic
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import BirkhoffVonNeumannDag.Specs
import BirkhoffVonNeumannDag.PositiveSupportHallPermutationWitness
import BirkhoffVonNeumannDag.DimOneSingletonBirkhoffEliminator
import BirkhoffVonNeumannDag.BirkhoffCaratheodoryDimensionBoundWitness
import BirkhoffVonNeumannDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (M : Fin n → Fin n → ℝ),
    1 ≤ n →
    (∀ i j : Fin n, 0 ≤ M i j) →
    (∀ i : Fin n, ∑ j : Fin n, M i j = 1) →
    (∀ j : Fin n, ∑ i : Fin n, M i j = 1) →
    ∃ (K : ℕ) (w : Fin K → ℝ) (σ : Fin K → Equiv.Perm (Fin n)),
      K ≤ (n - 1) ^ 2 + 1 ∧
      (∀ r : Fin K, 0 ≤ w r) ∧
      (∑ r : Fin K, w r = 1) ∧
      (∀ i j : Fin n, M i j = ∑ r : Fin K, w r * (if σ r i = j then 1 else 0))

theorem target_theorem : target_conjecture :=
  BirkhoffVonNeumannDag.ReductionGate.reduction_gate_ok
    BirkhoffVonNeumannDag.PositiveSupportHallPermutationWitness.pos_support_hall_perm_ok
    BirkhoffVonNeumannDag.DimOneSingletonBirkhoffEliminator.dim_one_bvn_ok
    BirkhoffVonNeumannDag.BirkhoffCaratheodoryDimensionBoundWitness.bvn_caratheodory_bound_ok

#print axioms SharpBounds.target_theorem
end SharpBounds
