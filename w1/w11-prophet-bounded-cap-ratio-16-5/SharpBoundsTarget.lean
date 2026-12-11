/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w11-prophet-bounded-cap-ratio-16-5/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring



open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-prophet-bounded-cap-ratio-16-5` — Optimal Stopping & Auctions · Prophet Inequalities):
    Bounded-Payoff Prophet Stopping Competitive Ratio at Surge Cap H = 16/5.
    Exact minimax two-period prophet competitive ratio H/(2H−1) = 16/27 when the future prize is bounded by H = 16/5, strictly exceeding Krengel–Sucheston's unbounded 1/2 floor. -/
def target_pred (C : ℝ) : Prop :=
  ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ ∀ α : ℝ,
    0 ≤ α → α ≤ 1 →
    C * (1 + α * ((11 : ℝ) / (5 : ℝ))) ≤ θ + (1 - θ) * α * ((16 : ℝ) / (5 : ℝ))

theorem target_bound : target_pred (16/27) := by
  refine ⟨16/27, by norm_num, by norm_num, ?_⟩
  intro α _ _
  exact le_of_eq (by ring)

end SharpBounds

#print axioms SharpBounds.target_bound
