/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w12-frank-wolfe-primal-gap-d3-l5-k11/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-frank-wolfe-primal-gap-d3-l5-k11` — Convex Optimization · Frank–Wolfe Projection-Free Methods):
    Frank–Wolfe Conditional-Gradient 11-Step Primal-Gap Constant (Initial Gap 3, Curvature 5).
    Exact finite-horizon Frank–Wolfe primal suboptimality bound (2D₀ + 2K·C_f)/((K+1)(K+2)) = 29/39 at horizon K = 11 (D₀ = 3, C_f = 5), strictly improving Jaggi's textbook envelope 2(D₀+C_f)/(K+2) = 16/13. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ h : ℕ → ℝ,
    0 ≤ h 0 → h 0 ≤ (3 : ℝ) →
    (∀ j : ℕ, j < 11 → (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) * h (j + 1) ≤
      (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) * h j + (10 : ℝ)) →
    h 11 ≤ C

private theorem telescope_gap (K : ℕ) (h : ℕ → ℝ) (D step : ℝ)
    (h0 : h 0 ≤ D)
    (hstep : ∀ j : ℕ, j < K → (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) * h (j + 1) ≤
      (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) * h j + step) :
    (((K + 1 : ℕ) : ℝ) * ((K + 2 : ℕ) : ℝ)) * h K ≤ 2 * D + (K : ℝ) * step := by
  induction K with
  | zero =>
    norm_num
    linarith only [h0]
  | succ n ih =>
    have hp := ih (fun j hj => hstep j (Nat.lt_trans hj (Nat.lt_succ_self n)))
    have hn := hstep n (Nat.lt_succ_self n)
    push_cast at hp hn ⊢
    change (((n : ℝ) + 1 + 1) * ((n : ℝ) + 1 + 2)) * h (n + 1) ≤
      2 * D + ((n : ℝ) + 1) * step
    nlinarith only [hp, hn]

theorem target_bound : target_pred (29 / 39) := by
  refine ⟨by norm_num, ?_⟩
  intro h _ h0 hstep
  have hb := telescope_gap 11 h 3 10 h0 hstep
  norm_num at hb
  linarith only [hb]

#print axioms target_bound

end SharpBounds
