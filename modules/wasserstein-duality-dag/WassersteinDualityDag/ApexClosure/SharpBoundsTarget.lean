/- CrowdSharp Constructive Sub-DAG Sink Module: `WassersteinDualityDag.ApexClosure`
   Role: Top-level .olean assembly sink importing WassersteinDualityDag building blocks to close summit-kantorovich-rubinstein-wasserstein
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import WassersteinDualityDag.Specs
import WassersteinDualityDag.KantorovichWeakTransportWitness
import WassersteinDualityDag.DoeblinMaximalDiagonalCouplingWitness
import WassersteinDualityDag.DiameterTransportDiagonalCapAdapter
import WassersteinDualityDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  (∀ (n : ℕ) (d : Fin n → Fin n → ℝ) (P Q f : Fin n → ℝ) (π : Fin n → Fin n → ℝ),
    (∀ i j : Fin n, 0 ≤ π i j ∧ |f i - f j| ≤ d i j) →
    (∀ i : Fin n, ∑ j : Fin n, π i j = P i) →
    (∀ j : Fin n, ∑ i : Fin n, π i j = Q j) →
    (∑ i : Fin n, f i * (P i - Q i)) ≤ ∑ i : Fin n, ∑ j : Fin n, π i j * d i j) ∧
  (∀ (n : ℕ) (D : ℝ) (d : Fin n → Fin n → ℝ) (P Q : Fin n → ℝ),
    0 ≤ D →
    (∀ i : Fin n, d i i = 0 ∧ 0 ≤ P i ∧ 0 ≤ Q i) →
    (∀ i j : Fin n, 0 ≤ d i j ∧ d i j ≤ D) →
    (∑ i : Fin n, P i = 1) → (∑ j : Fin n, Q j = 1) →
    ∃ π : Fin n → Fin n → ℝ,
      (∀ i j : Fin n, 0 ≤ π i j) ∧
      (∀ i : Fin n, ∑ j : Fin n, π i j = P i) ∧
      (∀ j : Fin n, ∑ i : Fin n, π i j = Q j) ∧
      (∑ i : Fin n, ∑ j : Fin n, π i j * d i j) ≤ D * ((1 / 2 : ℝ) * ∑ i : Fin n, |P i - Q i|))

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `WassersteinDualityDag.*` modules:
theorem target_theorem : target_conjecture :=
  WassersteinDualityDag.ReductionGate.reduction_gate_ok
    WassersteinDualityDag.KantorovichWeakTransportWitness.kantorovich_weak_ok
    WassersteinDualityDag.DoeblinMaximalDiagonalCouplingWitness.doeblin_tv_coupling_ok
    WassersteinDualityDag.DiameterTransportDiagonalCapAdapter.diam_transport_cap_ok

#print axioms target_theorem

end SharpBounds
