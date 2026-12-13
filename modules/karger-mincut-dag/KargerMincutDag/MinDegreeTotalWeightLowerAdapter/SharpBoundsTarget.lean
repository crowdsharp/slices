import KargerMincutDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace KargerMincutDag.MinDegreeTotalWeightLowerAdapter

theorem min_deg_total_weight_ok : Specs.MinDegreeTotalWeightLowerAdapterSpec := by
  intro n W c _ _ h
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ => h i)

#print axioms min_deg_total_weight_ok
end KargerMincutDag.MinDegreeTotalWeightLowerAdapter
