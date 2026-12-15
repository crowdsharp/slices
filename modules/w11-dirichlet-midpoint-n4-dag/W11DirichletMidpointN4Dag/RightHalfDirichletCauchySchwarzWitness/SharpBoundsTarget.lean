import W11DirichletMidpointN4Dag.Specs
import Mathlib.Algebra.Order.Chebyshev

open scoped Classical

namespace W11DirichletMidpointN4Dag.RightHalfDirichletCauchySchwarzWitness


theorem right_dirichlet_cs_ok : W11DirichletMidpointN4Dag.Specs.RightHalfDirichletCauchySchwarzWitnessSpec := by
  intro u hzero
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := Finset.range 2) (f := fun k => u (2 + k + 1) - u (2 + k))
  have ht := Finset.sum_range_sub (fun k => u (2 + k)) 2
  change (∑ k ∈ Finset.range 2, (u (2 + k + 1) - u (2 + k))) =
    u 4 - u 2 at ht
  rw [ht] at hcs
  simpa [Finset.card_range, hzero] using hcs

end W11DirichletMidpointN4Dag.RightHalfDirichletCauchySchwarzWitness
