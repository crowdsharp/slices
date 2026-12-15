import W11DirichletMidpointN18Dag.Specs
import Mathlib.Algebra.Order.Chebyshev

open scoped Classical

namespace W11DirichletMidpointN18Dag.RightHalfDirichletCauchySchwarzWitness


theorem right_dirichlet_cs_ok : W11DirichletMidpointN18Dag.Specs.RightHalfDirichletCauchySchwarzWitnessSpec := by
  intro u hzero
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := Finset.range 9) (f := fun k => u (9 + k + 1) - u (9 + k))
  have ht := Finset.sum_range_sub (fun k => u (9 + k)) 9
  change (∑ k ∈ Finset.range 9, (u (9 + k + 1) - u (9 + k))) =
    u 18 - u 9 at ht
  rw [ht] at hcs
  simpa [Finset.card_range, hzero] using hcs

end W11DirichletMidpointN18Dag.RightHalfDirichletCauchySchwarzWitness
