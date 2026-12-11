import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Bellman–Ford Reduced-Cost Walk Telescoping Lower Bound (`lemma-bellman-ford-path-potential-lower`): Proves that any feasible Bellman–Ford dual potential π furnishes a global lower bound on every s-to-t directed walk. -/
def lemma_bellman_ford_path_potential_lower_spec : Prop :=
  ∀ (n k : ℕ) (E : Fin n → Fin n → Prop) (w : Fin n → Fin n → ℝ)
    (pi : Fin n → ℝ) (p : Fin (k + 1) → Fin n),
    (∀ u v : Fin n, E u v → pi v - pi u ≤ w u v) →
    (∀ t : Fin k, E (p t.castSucc) (p t.succ)) →
    pi (p (Fin.last k)) - pi (p 0) ≤ ∑ t : Fin k, w (p t.castSucc) (p t.succ)

private theorem endpointSum {k : ℕ} (g : Fin (k+1) → ℝ) :
    ∑ t : Fin k, (g t.succ-g t.castSucc) = g (Fin.last k)-g 0 := by
  rw [Finset.sum_sub_distrib]
  linarith only [Fin.sum_univ_succ g, Fin.sum_univ_castSucc g]

theorem target_lemma : lemma_bellman_ford_path_potential_lower_spec := by
  intro n k E w pi p hw he
  rw [← endpointSum (fun t => pi (p t))]
  exact Finset.sum_le_sum fun t _ => hw _ _ (he t)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
