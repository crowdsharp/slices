import W11DirichletMidpointN10Dag.Specs
import Mathlib.Algebra.Order.Chebyshev

open scoped Classical

namespace W11DirichletMidpointN10Dag.RightHalfDirichletCauchySchwarzWitness


theorem right_dirichlet_cs_ok : W11DirichletMidpointN10Dag.Specs.RightHalfDirichletCauchySchwarzWitnessSpec := by
  intro u hzero
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := Finset.range 5) (f := fun k => u (5 + k + 1) - u (5 + k))
  have ht := Finset.sum_range_sub (fun k => u (5 + k)) 5
  change (∑ k ∈ Finset.range 5, (u (5 + k + 1) - u (5 + k))) =
    u 10 - u 5 at ht
  rw [ht] at hcs
  simpa [Finset.card_range, hzero] using hcs

end W11DirichletMidpointN10Dag.RightHalfDirichletCauchySchwarzWitness
