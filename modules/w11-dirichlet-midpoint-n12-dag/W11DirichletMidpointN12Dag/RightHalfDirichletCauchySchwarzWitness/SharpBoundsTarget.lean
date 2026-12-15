import W11DirichletMidpointN12Dag.Specs
import Mathlib.Algebra.Order.Chebyshev

open scoped Classical

namespace W11DirichletMidpointN12Dag.RightHalfDirichletCauchySchwarzWitness


theorem right_dirichlet_cs_ok : W11DirichletMidpointN12Dag.Specs.RightHalfDirichletCauchySchwarzWitnessSpec := by
  intro u hzero
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := Finset.range 6) (f := fun k => u (6 + k + 1) - u (6 + k))
  have ht := Finset.sum_range_sub (fun k => u (6 + k)) 6
  change (∑ k ∈ Finset.range 6, (u (6 + k + 1) - u (6 + k))) =
    u 12 - u 6 at ht
  rw [ht] at hcs
  simpa [Finset.card_range, hzero] using hcs

end W11DirichletMidpointN12Dag.RightHalfDirichletCauchySchwarzWitness
