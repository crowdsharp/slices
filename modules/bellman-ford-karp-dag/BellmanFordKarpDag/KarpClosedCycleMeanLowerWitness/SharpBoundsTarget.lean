import BellmanFordKarpDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace BellmanFordKarpDag.KarpClosedCycleMeanLowerWitness

theorem karp_cycle_mean_lower_ok : Specs.KarpClosedCycleMeanLowerWitnessSpec := by
  intro n k E w pi mu p hk hclosed hdual he
  have ht : (∑ t : Fin k, pi (p t.castSucc)) = ∑ t : Fin k, pi (p t.succ) := by
    have h₀ := Fin.sum_univ_succ (fun t => pi (p t))
    have h₁ := Fin.sum_univ_castSucc (fun t => pi (p t))
    rw [hclosed] at h₁
    linarith
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
    (fun t _ => hdual _ _ (he t))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ht, add_sub_cancel_right] at h
  exact (le_div_iff₀ (by exact_mod_cast (show 0 < k by omega))).mpr (by simpa [mul_comm] using h)

#print axioms karp_cycle_mean_lower_ok
end BellmanFordKarpDag.KarpClosedCycleMeanLowerWitness
