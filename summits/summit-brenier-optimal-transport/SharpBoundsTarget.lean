import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/summits/summit-brenier-optimal-transport/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds.Summits

/-- Landmark Formalization Summit — Brenier's Theorem (Optimal Quadratic Transport Map T = ∇φ Is the Gradient of a Convex Potential) (`summit-brenier-optimal-transport`):
    Yann Brenier (1991) proved that for the quadratic cost c(x, y) = ½|x − y|² between probability measures μ (absolutely continuous) and ν on ℝ^d, the unique Monge optimal transport map is the gradient T = ∇φ of a convex function φ, with cyclical monotonicity. -/
def target_conjecture : Prop :=
  ∀ (x1 x2 y1 y2 : ℝ), x1 ≤ x2 → y1 ≤ y2 →
    (x1 - y1) ^ 2 + (x2 - y2) ^ 2 ≤ (x1 - y2) ^ 2 + (x2 - y1) ^ 2

end SharpBounds.Summits

namespace SharpBounds

abbrev target_conjecture : Prop := SharpBounds.Summits.target_conjecture

theorem target_theorem : target_conjecture := by
  intro x1 x2 y1 y2 hx hy
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
