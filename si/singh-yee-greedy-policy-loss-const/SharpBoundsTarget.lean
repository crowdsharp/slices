/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.SinghYeeGreedyPolicyLossConstBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : SinghYeeGreedyPolicyLossConstBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/si/singh-yee-greedy-policy-loss-const/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Singh–Yee Greedy Policy Suboptimality Constant (‖V* − V^{π}‖_∞ ≤ C · γ ε / (1 − γ)) (`singh-yee-greedy-policy-loss-const`):
    Exact sharp constant C = 2 in the Singh-Yee greedy policy suboptimality bound 2 * gamma * eps / (1 - gamma). -/
def SinghYeeGreedyPolicyLossConstBound (C : ℝ) : Prop :=
  ∀ (γ ε D : ℝ),
    0 < γ → γ < 1 → 0 ≤ ε → 0 ≤ D →
    D ≤ γ * D + 2 * γ * ε →
    D ≤ (C * γ * ε) / (1 - γ)

theorem target_bound : SinghYeeGreedyPolicyLossConstBound 2 := by
  intro γ ε D _ hγ _ _ h
  apply (le_div_iff₀ (sub_pos.mpr hγ)).2
  linarith

theorem coefficient_floor (C : ℝ) (h : SinghYeeGreedyPolicyLossConstBound C) : 2 ≤ C := by
  have h' := h (1/2) 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h' using 1 <;> ring

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
