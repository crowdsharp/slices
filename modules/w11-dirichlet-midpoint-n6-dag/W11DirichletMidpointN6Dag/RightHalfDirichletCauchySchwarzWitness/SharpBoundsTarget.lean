import W11DirichletMidpointN6Dag.Specs
import Mathlib.Algebra.Order.Chebyshev

open scoped Classical

namespace W11DirichletMidpointN6Dag.RightHalfDirichletCauchySchwarzWitness


theorem right_dirichlet_cs_ok : W11DirichletMidpointN6Dag.Specs.RightHalfDirichletCauchySchwarzWitnessSpec := by
  intro u hzero
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := Finset.range 3) (f := fun k => u (3 + k + 1) - u (3 + k))
  have ht := Finset.sum_range_sub (fun k => u (3 + k)) 3
  change (∑ k ∈ Finset.range 3, (u (3 + k + 1) - u (3 + k))) =
    u 6 - u 3 at ht
  rw [ht] at hcs
  simpa [Finset.card_range, hzero] using hcs

end W11DirichletMidpointN6Dag.RightHalfDirichletCauchySchwarzWitness
