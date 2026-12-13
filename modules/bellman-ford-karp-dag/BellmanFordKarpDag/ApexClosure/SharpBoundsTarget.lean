/- CrowdSharp Constructive Sub-DAG Sink Module: `BellmanFordKarpDag.ApexClosure`
   Role: Top-level .olean assembly sink importing BellmanFordKarpDag building blocks to close summit-bellman-ford-karp-mean-cycle
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import BellmanFordKarpDag.Specs
import BellmanFordKarpDag.FinWalkTelescopingDiffAdapter
import BellmanFordKarpDag.BellmanFordWalkPotentialWitness
import BellmanFordKarpDag.KarpClosedCycleMeanLowerWitness
import BellmanFordKarpDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  (∀ (n k : ℕ) (E : Fin n → Fin n → Prop) (w : Fin n → Fin n → ℝ)
     (pi : Fin n → ℝ) (p : Fin (k + 1) → Fin n),
    (∀ u v : Fin n, E u v → pi v - pi u ≤ w u v) →
    (∀ t : Fin k, E (p t.castSucc) (p t.succ)) →
    pi (p (Fin.last k)) - pi (p 0) ≤ ∑ t : Fin k, w (p t.castSucc) (p t.succ)) ∧
  (∀ (n k : ℕ) (E : Fin n → Fin n → Prop) (w : Fin n → Fin n → ℝ)
     (pi : Fin n → ℝ) (mu : ℝ) (p : Fin (k + 1) → Fin n),
    1 ≤ k → p (Fin.last k) = p 0 →
    (∀ u v : Fin n, E u v → mu ≤ w u v + pi u - pi v) →
    (∀ t : Fin k, E (p t.castSucc) (p t.succ)) →
    mu ≤ (∑ t : Fin k, w (p t.castSucc) (p t.succ)) / (k : ℝ))

theorem target_theorem : target_conjecture :=
  BellmanFordKarpDag.ReductionGate.reduction_gate_ok
    BellmanFordKarpDag.BellmanFordWalkPotentialWitness.bellman_ford_walk_pot_ok
    BellmanFordKarpDag.KarpClosedCycleMeanLowerWitness.karp_cycle_mean_lower_ok

#print axioms SharpBounds.target_theorem
end SharpBounds
