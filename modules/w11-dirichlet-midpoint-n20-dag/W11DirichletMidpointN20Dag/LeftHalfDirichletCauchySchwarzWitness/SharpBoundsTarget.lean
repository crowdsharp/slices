import W11DirichletMidpointN20Dag.Specs
import Mathlib.Algebra.Order.Chebyshev

open scoped Classical

namespace W11DirichletMidpointN20Dag.LeftHalfDirichletCauchySchwarzWitness


theorem left_dirichlet_cs_ok : W11DirichletMidpointN20Dag.Specs.LeftHalfDirichletCauchySchwarzWitnessSpec := by
  intro u hzero
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := Finset.range 10) (f := fun j => u (j + 1) - u j)
  rw [Finset.sum_range_sub u 10] at hcs
  simpa [Finset.card_range, hzero] using hcs

end W11DirichletMidpointN20Dag.LeftHalfDirichletCauchySchwarzWitness
