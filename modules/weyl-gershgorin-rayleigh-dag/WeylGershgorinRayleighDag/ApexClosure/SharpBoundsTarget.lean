/- CrowdSharp Constructive Sub-DAG Sink Module: `WeylGershgorinRayleighDag.ApexClosure`
   Role: Top-level .olean assembly sink importing WeylGershgorinRayleighDag building blocks to close summit-courant-fischer-weyl-perturbation
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import WeylGershgorinRayleighDag.Specs
import WeylGershgorinRayleighDag.WeylUpperPerturbationWitness
import WeylGershgorinRayleighDag.WeylLowerPerturbationWitness
import WeylGershgorinRayleighDag.SymmetricGershgorinQuadraticCapWitness
import WeylGershgorinRayleighDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (A E : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) (M R : ℝ),
    1 ≤ n → 0 ≤ M → 0 ≤ R →
    (∀ i j : Fin n, A i j = A j i) →
    (∑ i : Fin n, (u i) ^ 2 = 1) →
    (∑ i : Fin n, (v i) ^ 2 = 1) →
    (∀ x : Fin n → ℝ, (∑ i : Fin n, (x i) ^ 2 = 1) →
      (∑ i : Fin n, ∑ j : Fin n, x i * (A i j + E i j) * x j) ≤
      (∑ i : Fin n, ∑ j : Fin n, u i * (A i j + E i j) * u j)) →
    (∀ x : Fin n → ℝ, (∑ i : Fin n, (x i) ^ 2 = 1) →
      (∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j) ≤
      (∑ i : Fin n, ∑ j : Fin n, v i * A i j * v j)) →
    (∀ x : Fin n → ℝ, (∑ i : Fin n, (x i) ^ 2 = 1) →
      |∑ i : Fin n, ∑ j : Fin n, x i * E i j * x j| ≤ M) →
    (∀ i : Fin n, ∑ j : Fin n, |A i j| ≤ R) →
    |(∑ i : Fin n, ∑ j : Fin n, u i * (A i j + E i j) * u j) -
     (∑ i : Fin n, ∑ j : Fin n, v i * A i j * v j)| ≤ M ∧
    |(∑ i : Fin n, ∑ j : Fin n, v i * A i j * v j)| ≤ R

theorem target_theorem : target_conjecture :=
  WeylGershgorinRayleighDag.ReductionGate.reduction_gate_ok
    WeylGershgorinRayleighDag.WeylUpperPerturbationWitness.weyl_upper_pert_ok
    WeylGershgorinRayleighDag.WeylLowerPerturbationWitness.weyl_lower_pert_ok
    WeylGershgorinRayleighDag.SymmetricGershgorinQuadraticCapWitness.symm_gershgorin_cap_ok

#print axioms SharpBounds.target_theorem
end SharpBounds
