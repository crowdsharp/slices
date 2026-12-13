import W9PolyakCond5Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace W9PolyakCond5Dag.GradientStepQuadraticSumExpansionAdapter

theorem grad_step_quad_exp_ok : Specs.GradientStepQuadraticSumExpansionAdapterSpec := by
  intro n u v
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms grad_step_quad_exp_ok
end W9PolyakCond5Dag.GradientStepQuadraticSumExpansionAdapter
