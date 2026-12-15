import HoffmanSingletonMooreDag.Specs
import HoffmanSingletonMooreDag.DiameterTwoMooreVertexBoundWitness
import HoffmanSingletonMooreDag.OddDiscriminantDividesFifteenAdapter
import HoffmanSingletonMooreDag.HoffmanSingletonEigenvalueIntegralityWitness
import HoffmanSingletonMooreDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  (∀ (n d : ℕ) (adj : Fin n → Fin n → Bool),
    1 ≤ n →
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ u : Fin n, (Finset.univ.filter (fun v => adj u v = true)).card = d) →
    (∀ u v : Fin n, u = v ∨ adj u v = true ∨ ∃ w : Fin n, adj u w = true ∧ adj w v = true) →
    n ≤ d ^ 2 + 1) ∧
  (∀ (d m₁ m₂ : ℕ),
    2 ≤ d → m₁ + m₂ = d ^ 2 →
    ((d : ℝ) + (m₁ : ℝ) * ((-1 + Real.sqrt (4 * (d : ℝ) - 3)) / 2) +
               (m₂ : ℝ) * ((-1 - Real.sqrt (4 * (d : ℝ) - 3)) / 2) = 0) →
    d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 57)

example : target_conjecture = HoffmanSingletonMooreDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  HoffmanSingletonMooreDag.ReductionGate.reduction_gate_ok
    HoffmanSingletonMooreDag.DiameterTwoMooreVertexBoundWitness.diam_two_moore_cap_ok
    HoffmanSingletonMooreDag.HoffmanSingletonEigenvalueIntegralityWitness.hoffman_singleton_int_ok

end SharpBounds
