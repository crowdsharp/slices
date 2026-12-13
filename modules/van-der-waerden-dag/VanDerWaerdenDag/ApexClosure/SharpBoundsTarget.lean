/- CrowdSharp Constructive Sub-DAG Sink Module: `VanDerWaerdenDag.ApexClosure`
   Role: Top-level .olean assembly sink importing VanDerWaerdenDag building blocks to close summit-egorychev-falikman-van-der-waerden
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import VanDerWaerdenDag.Specs
import VanDerWaerdenDag.LinearFormProductInitAdapter
import VanDerWaerdenDag.GurvitsCapacityStepWitness
import VanDerWaerdenDag.TelescopingFactorialAdapter
import VanDerWaerdenDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (M : Fin n → Fin n → ℝ),
    1 ≤ n →
    (∀ i j : Fin n, 0 ≤ M i j) →
    (∀ i : Fin n, ∑ j : Fin n, M i j = 1) →
    (∀ j : Fin n, ∑ i : Fin n, M i j = 1) →
    ((Nat.factorial n : ℝ) / ((n : ℝ) ^ n)) ≤
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M i (σ i)

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `VanDerWaerdenDag.*` modules:
-- theorem target_theorem : target_conjecture := ...

theorem target_theorem : target_conjecture := by

  exact VanDerWaerdenDag.ReductionGate.reduction_gate_ok
    VanDerWaerdenDag.LinearFormProductInitAdapter.linear_form_product_init_ok
    VanDerWaerdenDag.GurvitsCapacityStepWitness.gurvits_capacity_step_ok
    VanDerWaerdenDag.TelescopingFactorialAdapter.telescoping_factorial_ok

end SharpBounds

#print axioms SharpBounds.target_theorem
