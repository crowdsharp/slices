import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w12-frank-wolfe-primal-gap-d1-l5-k20/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-frank-wolfe-primal-gap-d1-l5-k20` — Convex Optimization · Frank–Wolfe Projection-Free Methods):
    Frank–Wolfe Conditional-Gradient 20-Step Primal-Gap Constant (Initial Gap 1, Curvature 5).
    Exact finite-horizon Frank–Wolfe primal suboptimality bound (2D₀ + 2K·C_f)/((K+1)(K+2)) = 101/231 at horizon K = 20 (D₀ = 1, C_f = 5), strictly improving Jaggi's textbook envelope 2(D₀+C_f)/(K+2) = 6/11. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ h : ℕ → ℝ,
    0 ≤ h 0 → h 0 ≤ (1 : ℝ) →
    (∀ j : ℕ, j < 20 → (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) * h (j + 1) ≤
      (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) * h j + (10 : ℝ)) →
    h 20 ≤ C

theorem target_bound : target_pred (101/231) := by
  refine ⟨by norm_num, ?_⟩
  intro h _ hinit hrec
  have hbound (j : ℕ) (hj : j ≤ 20) :
      (((j+1 : ℕ) : ℝ) * ((j+2 : ℕ) : ℝ))*h j ≤
        (2 : ℝ) + 10*(j : ℝ) := by
    induction j with
    | zero =>
      norm_num
      linarith only [hinit]
    | succ j ih =>
      have hstep := hrec j (by omega)
      have hprev := ih (by omega)
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hstep hprev ⊢
      nlinarith only [hstep, hprev]
  have hk := hbound 20 le_rfl
  norm_num at hk
  linarith only [hk]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
