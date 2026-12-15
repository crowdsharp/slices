import W11DoeblinMarkovS4Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum

namespace W11DoeblinMarkovS4Dag.ResidualRowSumHalfMassIdentityWitness

theorem residual_row_half_ok : W11DoeblinMarkovS4Dag.Specs.ResidualRowSumHalfMassIdentityWitnessSpec := by
  intro P d hrow
  have hhalf (i : Fin 4) : (∑ j : Fin 4, (P i j - ((1 : ℝ) / 8))) = 1 / 2 := by
    rw [Finset.sum_sub_distrib, hrow i]
    norm_num [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hhalf]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

#print axioms residual_row_half_ok

end W11DoeblinMarkovS4Dag.ResidualRowSumHalfMassIdentityWitness
