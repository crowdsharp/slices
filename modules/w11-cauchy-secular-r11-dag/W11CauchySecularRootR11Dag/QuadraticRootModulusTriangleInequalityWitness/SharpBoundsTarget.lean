import W11CauchySecularRootR11Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W11CauchySecularRootR11Dag.QuadraticRootModulusTriangleInequalityWitness


theorem root_mod_tri_ok : W11CauchySecularRootR11Dag.Specs.QuadraticRootModulusTriangleInequalityWitnessSpec := by
  intro c₁ c₀ x hc₁ hc₀ hx
  have he : x^2 = -(c₁ * x + c₀) := by linarith only [hx]
  calc
    |x|^2 = |c₁ * x + c₀| := by rw [← abs_pow, he, abs_neg]
    _ ≤ |c₁ * x| + |c₀| := abs_add_le _ _
    _ ≤ (10 : ℝ) * |x| + 11 := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hc₁ (abs_nonneg x)) hc₀

end W11CauchySecularRootR11Dag.QuadraticRootModulusTriangleInequalityWitness
