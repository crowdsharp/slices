import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w12-frank-wolfe-primal-gap-d1-l7-k12/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-frank-wolfe-primal-gap-d1-l7-k12` — Convex Optimization · Frank–Wolfe Projection-Free Methods):
    Frank–Wolfe Conditional-Gradient 12-Step Primal-Gap Constant (Initial Gap 1, Curvature 7).
    Exact finite-horizon Frank–Wolfe primal suboptimality bound (2D₀ + 2K·C_f)/((K+1)(K+2)) = 85/91 at horizon K = 12 (D₀ = 1, C_f = 7), strictly improving Jaggi's textbook envelope 2(D₀+C_f)/(K+2) = 8/7. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ h : ℕ → ℝ,
    0 ≤ h 0 → h 0 ≤ (1 : ℝ) →
    (∀ j : ℕ, j < 12 → (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) * h (j + 1) ≤
      (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) * h j + (14 : ℝ)) →
    h 12 ≤ C

theorem target_bound : target_pred (85/91) := by
  refine ⟨by norm_num, ?_⟩
  intro h _ hinit hrec
  have hstep0 := hrec 0 (by decide)
  have hstep1 := hrec 1 (by decide)
  have hstep2 := hrec 2 (by decide)
  have hstep3 := hrec 3 (by decide)
  have hstep4 := hrec 4 (by decide)
  have hstep5 := hrec 5 (by decide)
  have hstep6 := hrec 6 (by decide)
  have hstep7 := hrec 7 (by decide)
  have hstep8 := hrec 8 (by decide)
  have hstep9 := hrec 9 (by decide)
  have hstep10 := hrec 10 (by decide)
  have hstep11 := hrec 11 (by decide)
  norm_num at hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 hstep8 hstep9 hstep10 hstep11
  linarith only [hinit, hstep0, hstep1, hstep2, hstep3, hstep4, hstep5, hstep6, hstep7, hstep8, hstep9, hstep10, hstep11]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
