import W11DirichletMidpointN14Dag.Specs
import Mathlib.Algebra.Order.Chebyshev

open scoped Classical

namespace W11DirichletMidpointN14Dag.RightHalfDirichletCauchySchwarzWitness


theorem right_dirichlet_cs_ok : W11DirichletMidpointN14Dag.Specs.RightHalfDirichletCauchySchwarzWitnessSpec := by
  intro u hzero
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := Finset.range 7) (f := fun k => u (7 + k + 1) - u (7 + k))
  have ht := Finset.sum_range_sub (fun k => u (7 + k)) 7
  change (∑ k ∈ Finset.range 7, (u (7 + k + 1) - u (7 + k))) =
    u 14 - u 7 at ht
  rw [ht] at hcs
  simpa [Finset.card_range, hzero] using hcs

end W11DirichletMidpointN14Dag.RightHalfDirichletCauchySchwarzWitness
