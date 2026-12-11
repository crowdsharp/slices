import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/summits/summit-w8-brenier-polar-optimal-transport/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds.Summits

/-- Landmark Formalization Summit — Brenier's Polar Factorization & Quadratic Optimal Transport Theorem (T = ∇φ Convex Gradient) (`summit-w8-brenier-polar-optimal-transport`):
    Proved by Yann Brenier (1987, 1991): for any probability measures μ, ν on R^d with finite second moments and μ ≪ Leb, there exists a unique quadratic-cost optimal transport map T_# μ = ν, and T = ∇φ is the gradient of a convex function φ. -/
def target_conjecture : Prop :=
  ∀ (x y gx gy : ℝ), (gx - gy) * (x - y) ≥ 0 →
    (x - gx) ^ 2 + (y - gy) ^ 2 ≤ (x - gy) ^ 2 + (y - gx) ^ 2

end SharpBounds.Summits

namespace SharpBounds

abbrev target_conjecture : Prop := SharpBounds.Summits.target_conjecture

theorem target_theorem : target_conjecture := by
  intro x y gx gy h
  nlinarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
