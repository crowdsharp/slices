import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Bellman–Ford Dual-Potential to Shortest-Walk Weak-Duality Ratio (w(P) ≥ C · (π(t) − π(s))) (`bellman-ford-potential-weak-duality-ratio`):
    Exact sharp constant C = 1 in Bellman–Ford shortest-path LP weak duality. -/
def BellmanFordPotentialWeakDualityRatioBound (C : ℝ) : Prop :=
  ∀ (n k : ℕ) (E : Fin n → Fin n → Prop) (w : Fin n → Fin n → ℝ)
    (pi : Fin n → ℝ) (p : Fin (k + 1) → Fin n),
    pi (p 0) ≤ pi (p (Fin.last k)) →
    (∀ u v : Fin n, E u v → pi v - pi u ≤ w u v) →
    (∀ t : Fin k, E (p t.castSucc) (p t.succ)) →
    C * (pi (p (Fin.last k)) - pi (p 0)) ≤ ∑ t : Fin k, w (p t.castSucc) (p t.succ)

end SharpBounds

namespace SharpBounds
private theorem endpointSum {k : ℕ} (g : Fin (k+1) → ℝ) :
    ∑ t : Fin k, (g t.succ-g t.castSucc) = g (Fin.last k)-g 0 := by
  rw [Finset.sum_sub_distrib]
  linarith only [Fin.sum_univ_succ g, Fin.sum_univ_castSucc g]

theorem target_bound : BellmanFordPotentialWeakDualityRatioBound (1) := by
  intro n k E w pi p _ hw he
  rw [one_mul]
  rw [← endpointSum (fun t => pi (p t))]
  exact Finset.sum_le_sum fun t _ => hw _ _ (he t)
end SharpBounds

#print axioms SharpBounds.target_bound
