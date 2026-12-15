import W11DirichletMidpointN16Dag.Specs
import Mathlib.Algebra.Order.Chebyshev

open scoped Classical

namespace W11DirichletMidpointN16Dag.RightHalfDirichletCauchySchwarzWitness


theorem right_dirichlet_cs_ok : W11DirichletMidpointN16Dag.Specs.RightHalfDirichletCauchySchwarzWitnessSpec := by
  intro u hzero
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := Finset.range 8) (f := fun k => u (8 + k + 1) - u (8 + k))
  have ht := Finset.sum_range_sub (fun k => u (8 + k)) 8
  change (∑ k ∈ Finset.range 8, (u (8 + k + 1) - u (8 + k))) =
    u 16 - u 8 at ht
  rw [ht] at hcs
  simpa [Finset.card_range, hzero] using hcs

end W11DirichletMidpointN16Dag.RightHalfDirichletCauchySchwarzWitness
