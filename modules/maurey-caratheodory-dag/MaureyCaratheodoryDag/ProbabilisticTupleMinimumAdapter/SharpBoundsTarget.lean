import MaureyCaratheodoryDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace MaureyCaratheodoryDag.ProbabilisticTupleMinimumAdapter


theorem prob_tuple_min_ok : MaureyCaratheodoryDag.Specs.ProbabilisticTupleMinimumAdapterSpec := by
  classical
  intro m k W E B hm hw hmass hmean
  by_contra! h
  have hpos : ∃ idx : Fin k → Fin m, 0 < W idx := by
    by_contra! h'
    have hzero : W = 0 := funext (fun idx => le_antisymm (h' idx) (hw idx))
    simp [hzero] at hmass
  obtain ⟨idx, hidx⟩ := hpos
  have hsum : (∑ t : Fin k → Fin m, W t * B) < ∑ t : Fin k → Fin m, W t * E t :=
    Finset.sum_lt_sum (fun t _ => mul_le_mul_of_nonneg_left (h t).le (hw t))
      ⟨idx, Finset.mem_univ _, mul_lt_mul_of_pos_left (h idx) hidx⟩
  rw [← Finset.sum_mul, hmass, one_mul] at hsum
  exact (not_lt_of_ge hmean) hsum

end MaureyCaratheodoryDag.ProbabilisticTupleMinimumAdapter
