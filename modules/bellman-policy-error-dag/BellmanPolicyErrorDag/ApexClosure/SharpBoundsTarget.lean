/- CrowdSharp Constructive Sub-DAG Sink Module: `BellmanPolicyErrorDag.ApexClosure`
   Role: Top-level .olean assembly sink importing BellmanPolicyErrorDag building blocks to close summit-bellman-contraction-policy-improvement
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import BellmanPolicyErrorDag.Specs
import BellmanPolicyErrorDag.SingleStepGreedySuboptimalityWitness
import BellmanPolicyErrorDag.PolicyDifferenceRecursiveBoundAdapter
import BellmanPolicyErrorDag.FiniteStateMaximumAttainmentAdapter
import BellmanPolicyErrorDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (S A : ℕ) (γ ε : ℝ) (R : Fin S → Fin A → ℝ) (P : Fin S → Fin A → Fin S → ℝ)
    (V_star V_hat V_pi : Fin S → ℝ) (pi : Fin S → Fin A),
    1 ≤ S → 1 ≤ A → 0 ≤ γ → γ < 1 → 0 ≤ ε →
    (∀ s : Fin S, ∀ a : Fin A, (∀ s' : Fin S, 0 ≤ P s a s') ∧ (∑ s' : Fin S, P s a s' = 1)) →
    (∀ s : Fin S, ∀ a : Fin A, R s a + γ * (∑ s' : Fin S, P s a s' * V_star s') ≤ V_star s) →
    (∀ s : Fin S, ∃ a_opt : Fin A, V_star s = R s a_opt + γ * (∑ s' : Fin S, P s a_opt s' * V_star s')) →
    (∀ s : Fin S, |V_hat s - V_star s| ≤ ε) →
    (∀ s : Fin S, ∀ a : Fin A,
      R s a + γ * (∑ s' : Fin S, P s a s' * V_hat s') ≤
      R s (pi s) + γ * (∑ s' : Fin S, P s (pi s) s' * V_hat s')) →
    (∀ s : Fin S, V_pi s = R s (pi s) + γ * (∑ s' : Fin S, P s (pi s) s' * V_pi s')) →
    ∀ s : Fin S, V_star s - V_pi s ≤ (2 * γ * ε) / (1 - γ)

theorem target_theorem : target_conjecture :=
  BellmanPolicyErrorDag.ReductionGate.reduction_gate_ok
    BellmanPolicyErrorDag.SingleStepGreedySuboptimalityWitness.single_step_greedy_subopt_ok
    BellmanPolicyErrorDag.PolicyDifferenceRecursiveBoundAdapter.policy_diff_rec_bound_ok

#print axioms target_theorem

end SharpBounds
