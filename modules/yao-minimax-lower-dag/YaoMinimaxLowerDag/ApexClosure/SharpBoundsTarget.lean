/- CrowdSharp Constructive Sub-DAG Sink Module: `YaoMinimaxLowerDag.ApexClosure`
   Role: Top-level .olean assembly sink importing YaoMinimaxLowerDag building blocks to close summit-yao-minimax-randomized-lower
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import YaoMinimaxLowerDag.Specs
import YaoMinimaxLowerDag.BilinearCostSumSwapAdapter
import YaoMinimaxLowerDag.SimplexWeightedMinimumWitness
import YaoMinimaxLowerDag.SimplexWeightedMaximumWitness
import YaoMinimaxLowerDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (A X : ℕ) (cost : Fin A → Fin X → ℝ) (p : Fin A → ℝ) (μ : Fin X → ℝ),
    1 ≤ A → 1 ≤ X →
    (∀ a : Fin A, 0 ≤ p a) → (∑ a : Fin A, p a = 1) →
    (∀ x : Fin X, 0 ≤ μ x) → (∑ x : Fin X, μ x = 1) →
    ∃ (a_best : Fin A) (x_worst : Fin X),
      (∑ x : Fin X, μ x * cost a_best x) ≤ (∑ a : Fin A, p a * cost a x_worst)

theorem target_theorem : target_conjecture :=
  YaoMinimaxLowerDag.ReductionGate.reduction_gate_ok
    YaoMinimaxLowerDag.BilinearCostSumSwapAdapter.bilinear_cost_swap_ok
    YaoMinimaxLowerDag.SimplexWeightedMinimumWitness.simplex_weighted_min_ok
    YaoMinimaxLowerDag.SimplexWeightedMaximumWitness.simplex_weighted_max_ok

#print axioms SharpBounds.target_theorem
end SharpBounds
