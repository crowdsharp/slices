import W11CauchySecularRootR5Dag.Specs
import W11CauchySecularRootR5Dag.QuadraticRootModulusTriangleInequalityWitness
import W11CauchySecularRootR5Dag.SecularPolynomialFactorizationAdapter
import W11CauchySecularRootR5Dag.NonnegativeModulusRootCapEliminator
import W11CauchySecularRootR5Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ c₁ c₀ x : ℝ,
    |c₁| ≤ (4 : ℝ) → |c₀| ≤ (5 : ℝ) →
    x ^ 2 + c₁ * x + c₀ = 0 →
    |x| ≤ (5 : ℝ)

theorem target_theorem : target_conjecture :=
  W11CauchySecularRootR5Dag.ReductionGate.reduction_gate_ok
    W11CauchySecularRootR5Dag.QuadraticRootModulusTriangleInequalityWitness.root_mod_tri_ok
    W11CauchySecularRootR5Dag.SecularPolynomialFactorizationAdapter.secular_factor_ok
    W11CauchySecularRootR5Dag.NonnegativeModulusRootCapEliminator.nonneg_root_cap_ok

end SharpBounds
