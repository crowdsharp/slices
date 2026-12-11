/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w11-prophet-inequality-bounded-cap-h8`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w11-prophet-inequality-bounded-cap-h8/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring



open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Summit (`summit-w11-prophet-inequality-bounded-cap-h8`, `S-2077`):
    Bounded-Payoff Prophet Stopping Competitive Theorem at Payoff Cap H = 8.
    Certifies that against any two-stage prophet distribution capped at H = 8, mixed threshold stopping achieves competitive ratio H/(2H−1) = 8/15 > 1/2.
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w11-prophet-inequality-bounded-cap-h8/`. -/
def target_conjecture : Prop :=
  ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ ∀ α : ℝ,
    0 ≤ α → α ≤ 1 →
    ((8 : ℝ) / (15 : ℝ)) * (1 + α * (7 : ℝ)) ≤ θ + (1 - θ) * α * (8 : ℝ)

theorem target_theorem : target_conjecture := by
  refine ⟨8/15, by norm_num, by norm_num, ?_⟩
  intro α _ _
  exact le_of_eq (by ring)

end SharpBounds

#print axioms SharpBounds.target_theorem
