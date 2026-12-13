import W9PolyakCond11Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace W9PolyakCond11Dag.GradientStepQuadraticSumExpansionAdapter


theorem grad_step_quad_exp_ok : W9PolyakCond11Dag.Specs.GradientStepQuadraticSumExpansionAdapterSpec := by
  intro d u v
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end W9PolyakCond11Dag.GradientStepQuadraticSumExpansionAdapter
