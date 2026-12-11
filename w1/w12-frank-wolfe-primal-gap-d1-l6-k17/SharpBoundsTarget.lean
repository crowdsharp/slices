/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w12-frank-wolfe-primal-gap-d1-l6-k17/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- @donor: telescoping-quadratic-denominator | Induction for normalized primal-gap recurrences.
-/
private theorem weighted_gap (h : ℕ → ℝ) (initial M : ℝ) (K : ℕ)
    (h0 : h 0 ≤ initial)
    (hstep : ∀ j : ℕ, j < K →
      (((j+2 : ℕ) : ℝ) * ((j+3 : ℕ) : ℝ)) * h (j+1) ≤
        (((j+1 : ℕ) : ℝ) * ((j+2 : ℕ) : ℝ)) * h j + M) :
    (((K+1 : ℕ) : ℝ) * ((K+2 : ℕ) : ℝ)) * h K ≤ 2*initial+M*K := by
  induction K with
  | zero => norm_num; linarith
  | succ K ih =>
    have hh := ih (fun j hj => hstep j (Nat.lt_trans hj (Nat.lt_succ_self K)))
    have hj := hstep K (Nat.lt_succ_self K)
    push_cast at hh hj ⊢
    nlinarith only [hh, hj]

example (h : ℕ → ℝ) (h0 : h 0 ≤ 1)
    (hstep : ∀ j : ℕ, j < 2 →
      (((j+2 : ℕ) : ℝ) * ((j+3 : ℕ) : ℝ)) * h (j+1) ≤
        (((j+1 : ℕ) : ℝ) * ((j+2 : ℕ) : ℝ)) * h j + 7) : h 2 ≤ 4/3 := by
  have h := weighted_gap h 1 7 2 h0 hstep
  norm_num at h ⊢
  linarith
/- @end_donor -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-frank-wolfe-primal-gap-d1-l6-k17` — Convex Optimization · Frank–Wolfe Projection-Free Methods):
    Frank–Wolfe Conditional-Gradient 17-Step Primal-Gap Constant (Initial Gap 1, Curvature 6).
    Exact finite-horizon Frank–Wolfe primal suboptimality bound (2D₀ + 2K·C_f)/((K+1)(K+2)) = 103/171 at horizon K = 17 (D₀ = 1, C_f = 6), strictly improving Jaggi's textbook envelope 2(D₀+C_f)/(K+2) = 14/19. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ h : ℕ → ℝ,
    0 ≤ h 0 → h 0 ≤ (1 : ℝ) →
    (∀ j : ℕ, j < 17 → (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) * h (j + 1) ≤
      (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) * h j + (12 : ℝ)) →
    h 17 ≤ C

theorem target_bound : target_pred (103/171) := by
  refine ⟨by norm_num, ?_⟩
  intro h _ h0 hs
  have hh := weighted_gap h 1 12 17 h0 hs
  norm_num at hh ⊢
  linarith only [hh]

end SharpBounds

#print axioms SharpBounds.target_bound
