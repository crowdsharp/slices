import W11CauchySecularRootR10Dag.Specs
import W11CauchySecularRootR10Dag.QuadraticRootModulusTriangleInequalityWitness
import W11CauchySecularRootR10Dag.SecularPolynomialFactorizationAdapter
import W11CauchySecularRootR10Dag.NonnegativeModulusRootCapEliminator
import W11CauchySecularRootR10Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ c₁ c₀ x : ℝ,
    |c₁| ≤ (9 : ℝ) → |c₀| ≤ (10 : ℝ) →
    x ^ 2 + c₁ * x + c₀ = 0 →
    |x| ≤ (10 : ℝ)

theorem target_theorem : target_conjecture :=
  W11CauchySecularRootR10Dag.ReductionGate.reduction_gate_ok
    W11CauchySecularRootR10Dag.QuadraticRootModulusTriangleInequalityWitness.root_mod_tri_ok
    W11CauchySecularRootR10Dag.SecularPolynomialFactorizationAdapter.secular_factor_ok
    W11CauchySecularRootR10Dag.NonnegativeModulusRootCapEliminator.nonneg_root_cap_ok

end SharpBounds
