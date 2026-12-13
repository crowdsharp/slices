import W11DirichletMidpointN8Dag.Specs
import Mathlib.Algebra.Order.Chebyshev

open scoped Classical

namespace W11DirichletMidpointN8Dag.RightHalfDirichletCauchySchwarzWitness


theorem right_dirichlet_cs_ok : W11DirichletMidpointN8Dag.Specs.RightHalfDirichletCauchySchwarzWitnessSpec := by
  intro u hzero
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := Finset.range 4) (f := fun k => u (4 + k + 1) - u (4 + k))
  have ht := Finset.sum_range_sub (fun k => u (4 + k)) 4
  change (∑ k ∈ Finset.range 4, (u (4 + k + 1) - u (4 + k))) =
    u 8 - u 4 at ht
  rw [ht] at hcs
  simpa [Finset.card_range, hzero] using hcs

end W11DirichletMidpointN8Dag.RightHalfDirichletCauchySchwarzWitness
