import W11DoeblinMarkovS10Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum

open scoped Classical

namespace W11DoeblinMarkovS10Dag.ResidualRowSumHalfMassIdentityWitness


theorem residual_row_half_ok : W11DoeblinMarkovS10Dag.Specs.ResidualRowSumHalfMassIdentityWitnessSpec := by
  intro P d hrow
  have hres (i : Fin 10) :
      (∑ j : Fin 10, (P i j - (1 : ℝ) / 20)) = (1 : ℝ) / 2 := by
    rw [Finset.sum_sub_distrib, hrow i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hres]
  rw [← Finset.sum_mul, mul_comm]

end W11DoeblinMarkovS10Dag.ResidualRowSumHalfMassIdentityWitness
