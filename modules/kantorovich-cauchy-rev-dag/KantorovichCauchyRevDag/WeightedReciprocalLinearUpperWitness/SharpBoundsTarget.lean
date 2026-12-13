import KantorovichCauchyRevDag.Specs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace KantorovichCauchyRevDag.WeightedReciprocalLinearUpperWitness


theorem weighted_recip_lin_ok : KantorovichCauchyRevDag.Specs.WeightedReciprocalLinearUpperWitnessSpec := by
  intro n lam w m M hm hμ hw hsum
  calc
    _ ≤ ∑ i, w i * ((M + m - lam i) / (m * M)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (hw i)
      have hl : 0 < lam i := hm.trans_le (hμ i).1
      apply (div_le_div_iff₀ hl (mul_pos hm (hl.trans_le (hμ i).2))).2
      nlinarith [mul_nonneg (sub_nonneg.2 (hμ i).2) (sub_nonneg.2 (hμ i).1)]
    _ = _ := by
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]

end KantorovichCauchyRevDag.WeightedReciprocalLinearUpperWitness
