import DobrushinMarkovMixingDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace DobrushinMarkovMixingDag.RankOneMinorizationCancellationAdapter

theorem rank_one_cancel_ok : Specs.RankOneMinorizationCancellationAdapterSpec := by
  intro n P π₀ μ ν ε hμ hν j
  have hmass : (∑ i : Fin n, (μ i - ν i)) = 0 := by
    rw [Finset.sum_sub_distrib, hμ, hν, sub_self]
  symm
  calc
    _ = ∑ i : Fin n, ((μ i * P i j - ν i * P i j) - (μ i - ν i) * (ε * π₀ j)) := by
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, zero_mul, sub_zero,
        Finset.sum_sub_distrib]

#print axioms rank_one_cancel_ok
end DobrushinMarkovMixingDag.RankOneMinorizationCancellationAdapter
