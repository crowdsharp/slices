/- CrowdSharp Constructive Sub-DAG Sink Module: `W11CauchySecularRootR6Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W11CauchySecularRootR6Dag building blocks to close summit-w11-cauchy-secular-quadratic-root-bound-r6
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W11CauchySecularRootR6Dag.Specs
import W11CauchySecularRootR6Dag.QuadraticRootModulusTriangleInequalityWitness
import W11CauchySecularRootR6Dag.SecularPolynomialFactorizationAdapter
import W11CauchySecularRootR6Dag.NonnegativeModulusRootCapEliminator
import W11CauchySecularRootR6Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ c₁ c₀ x : ℝ,
    |c₁| ≤ (5 : ℝ) → |c₀| ≤ (6 : ℝ) →
    x ^ 2 + c₁ * x + c₀ = 0 →
    |x| ≤ (6 : ℝ)

example : target_conjecture = W11CauchySecularRootR6Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W11CauchySecularRootR6Dag.ReductionGate.reduction_gate_ok
    W11CauchySecularRootR6Dag.QuadraticRootModulusTriangleInequalityWitness.root_mod_tri_ok
    W11CauchySecularRootR6Dag.SecularPolynomialFactorizationAdapter.secular_factor_ok
    W11CauchySecularRootR6Dag.NonnegativeModulusRootCapEliminator.nonneg_root_cap_ok

end SharpBounds

#print axioms SharpBounds.target_theorem
