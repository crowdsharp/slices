/- CrowdSharp Constructive Sub-DAG Sink Module: `LpMinimaxDualityDag.ApexClosure`
   Role: Top-level .olean assembly sink importing LpMinimaxDualityDag building blocks to close summit-lp-strong-duality-minimax
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import LpMinimaxDualityDag.Specs
import LpMinimaxDualityDag.WeakMinimaxInequalityAdapter
import LpMinimaxDualityDag.SingleRowOrColMinimaxEliminator
import LpMinimaxDualityDag.VilleSeparatingSimplexMinimaxWitness
import LpMinimaxDualityDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (m n : ℕ) (A : Fin m → Fin n → ℝ),
    1 ≤ m → 1 ≤ n →
    ∃ (p : Fin m → ℝ) (q : Fin n → ℝ) (v : ℝ),
      (∀ i : Fin m, 0 ≤ p i) ∧ (∑ i : Fin m, p i = 1) ∧
      (∀ j : Fin n, 0 ≤ q j) ∧ (∑ j : Fin n, q j = 1) ∧
      (∀ j : Fin n, v ≤ ∑ i : Fin m, p i * A i j) ∧
      (∀ i : Fin m, (∑ j : Fin n, A i j * q j) ≤ v)

theorem target_theorem : target_conjecture :=
  LpMinimaxDualityDag.ReductionGate.reduction_gate_ok
    LpMinimaxDualityDag.SingleRowOrColMinimaxEliminator.single_row_or_col_minimax_ok
    LpMinimaxDualityDag.VilleSeparatingSimplexMinimaxWitness.ville_simplex_minimax_ok

#print axioms SharpBounds.target_theorem
end SharpBounds
