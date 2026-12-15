import W11DirichletMidpointN20Dag.Specs
import Mathlib.Algebra.Order.Chebyshev

open scoped Classical

namespace W11DirichletMidpointN20Dag.RightHalfDirichletCauchySchwarzWitness


theorem right_dirichlet_cs_ok : W11DirichletMidpointN20Dag.Specs.RightHalfDirichletCauchySchwarzWitnessSpec := by
  intro u hzero
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := Finset.range 10) (f := fun k => u (10 + k + 1) - u (10 + k))
  have ht := Finset.sum_range_sub (fun k => u (10 + k)) 10
  change (∑ k ∈ Finset.range 10, (u (10 + k + 1) - u (10 + k))) =
    u 20 - u 10 at ht
  rw [ht] at hcs
  simpa [Finset.card_range, hzero] using hcs

end W11DirichletMidpointN20Dag.RightHalfDirichletCauchySchwarzWitness
