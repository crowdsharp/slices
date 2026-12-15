import W11DoeblinMarkovS11Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum

open scoped Classical

namespace W11DoeblinMarkovS11Dag.ResidualRowSumHalfMassIdentityWitness


theorem residual_row_half_ok : W11DoeblinMarkovS11Dag.Specs.ResidualRowSumHalfMassIdentityWitnessSpec := by
  intro P d hrow
  have hres (i : Fin 11) :
      (∑ j : Fin 11, (P i j - (1 : ℝ) / 22)) = (1 : ℝ) / 2 := by
    rw [Finset.sum_sub_distrib, hrow i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hres]
  rw [← Finset.sum_mul, mul_comm]

end W11DoeblinMarkovS11Dag.ResidualRowSumHalfMassIdentityWitness
