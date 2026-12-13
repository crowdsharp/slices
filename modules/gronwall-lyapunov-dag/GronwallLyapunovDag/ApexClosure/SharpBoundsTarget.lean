/- CrowdSharp Constructive Sub-DAG Sink Module: `GronwallLyapunovDag.ApexClosure`
   Role: Top-level .olean assembly sink importing GronwallLyapunovDag building blocks to close summit-discrete-gronwall-lyapunov-control
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import GronwallLyapunovDag.Specs
import GronwallLyapunovDag.OnePlusMulLeExpAdapter
import GronwallLyapunovDag.DiscreteGronwallEnvelopeWitness
import GronwallLyapunovDag.QuadraticLyapunovDecayWitness
import GronwallLyapunovDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  (∀ (u a : ℕ → ℝ),
    0 ≤ u 0 →
    (∀ k : ℕ, 0 ≤ u k ∧ 0 ≤ a k ∧ u (k + 1) ≤ (1 + a k) * u k) →
    ∀ n : ℕ, u n ≤ u 0 * Real.exp (∑ k ∈ Finset.range n, a k)) ∧
  (∀ (d : ℕ) (A P : Fin d → Fin d → ℝ) (α β γ : ℝ) (x : ℕ → (Fin d → ℝ)),
    0 < α → α ≤ β → 0 < γ → γ ≤ β →
    (∀ v : Fin d → ℝ, α * (∑ i : Fin d, (v i) ^ 2) ≤ (∑ i : Fin d, ∑ j : Fin d, v i * P i j * v j) ∧
                      (∑ i : Fin d, ∑ j : Fin d, v i * P i j * v j) ≤ β * (∑ i : Fin d, (v i) ^ 2)) →
    (∀ v : Fin d → ℝ,
      let Av : Fin d → ℝ := fun i => ∑ j : Fin d, A i j * v j
      (∑ i : Fin d, ∑ j : Fin d, Av i * P i j * Av j) - (∑ i : Fin d, ∑ j : Fin d, v i * P i j * v j) ≤
        -γ * (∑ i : Fin d, (v i) ^ 2)) →
    (∀ (k : ℕ) (i : Fin d), x (k + 1) i = ∑ j : Fin d, A i j * x k j) →
    ∀ k : ℕ, (∑ i : Fin d, (x k i) ^ 2) ≤ (β / α) * ((1 - γ / β) ^ k) * (∑ i : Fin d, (x 0 i) ^ 2))

theorem target_theorem : target_conjecture :=
  GronwallLyapunovDag.ReductionGate.reduction_gate_ok
    GronwallLyapunovDag.DiscreteGronwallEnvelopeWitness.discrete_gronwall_env_ok
    GronwallLyapunovDag.QuadraticLyapunovDecayWitness.quad_lyapunov_decay_ok

#print axioms SharpBounds.target_theorem
end SharpBounds
