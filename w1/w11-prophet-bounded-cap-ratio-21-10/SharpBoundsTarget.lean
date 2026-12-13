import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w11-prophet-bounded-cap-ratio-21-10/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-prophet-bounded-cap-ratio-21-10` — Optimal Stopping & Auctions · Prophet Inequalities):
    Bounded-Payoff Prophet Stopping Competitive Ratio at Surge Cap H = 21/10.
    Exact minimax two-period prophet competitive ratio H/(2H−1) = 21/32 when the future prize is bounded by H = 21/10, strictly exceeding Krengel–Sucheston's unbounded 1/2 floor. -/
def target_pred (C : ℝ) : Prop :=
  ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ ∀ α : ℝ,
    0 ≤ α → α ≤ 1 →
    C * (1 + α * ((11 : ℝ) / (10 : ℝ))) ≤ θ + (1 - θ) * α * ((21 : ℝ) / (10 : ℝ))

theorem target_bound : target_pred (21/32) := by
  refine ⟨(21/32 : ℝ), by norm_num, by norm_num, ?_⟩
  intro α _ _
  nlinarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
