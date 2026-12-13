import W11CauchySecularRootR11Dag.Specs
import W11CauchySecularRootR11Dag.QuadraticRootModulusTriangleInequalityWitness
import W11CauchySecularRootR11Dag.SecularPolynomialFactorizationAdapter
import W11CauchySecularRootR11Dag.NonnegativeModulusRootCapEliminator
import W11CauchySecularRootR11Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ c₁ c₀ x : ℝ,
    |c₁| ≤ (10 : ℝ) → |c₀| ≤ (11 : ℝ) →
    x ^ 2 + c₁ * x + c₀ = 0 →
    |x| ≤ (11 : ℝ)

theorem target_theorem : target_conjecture :=
  W11CauchySecularRootR11Dag.ReductionGate.reduction_gate_ok
    W11CauchySecularRootR11Dag.QuadraticRootModulusTriangleInequalityWitness.root_mod_tri_ok
    W11CauchySecularRootR11Dag.SecularPolynomialFactorizationAdapter.secular_factor_ok
    W11CauchySecularRootR11Dag.NonnegativeModulusRootCapEliminator.nonneg_root_cap_ok

end SharpBounds
