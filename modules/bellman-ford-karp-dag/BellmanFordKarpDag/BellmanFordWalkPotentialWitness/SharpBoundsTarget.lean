import BellmanFordKarpDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace BellmanFordKarpDag.BellmanFordWalkPotentialWitness


theorem bellman_ford_walk_pot_ok : BellmanFordKarpDag.Specs.BellmanFordWalkPotentialWitnessSpec := by
  intro n k E w π p hpotential hedge
  let g : Fin (k + 1) → ℝ := fun t => π (p t)
  have htel : (∑ t : Fin k, (g t.succ - g t.castSucc)) = g (Fin.last k) - g 0 := by
    rw [Finset.sum_sub_distrib]
    linarith only [Fin.sum_univ_succ g, Fin.sum_univ_castSucc g]
  rw [show π (p (Fin.last k)) - π (p 0) = g (Fin.last k) - g 0 from rfl, ← htel]
  exact Finset.sum_le_sum fun t _ => hpotential _ _ (hedge t)

end BellmanFordKarpDag.BellmanFordWalkPotentialWitness
