/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w12-frank-wolfe-all-horizon-primal-gap-l1`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w12-frank-wolfe-all-horizon-primal-gap-l1/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Summit (`summit-w12-frank-wolfe-all-horizon-primal-gap-l1`, `S-2211`):
    Frank–Wolfe All-Horizon Conditional-Gradient Primal-Gap Telescoping Theorem (Curvature C_f = 1).
    Establishes the exact all-horizon conditional-gradient primal suboptimality bound h_K ≤ (2 + 2K)/((K+1)(K+2)) for curvature C_f = 1 and step sizes γ_j = 2/(j+2).
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w12-frank-wolfe-all-horizon-primal-gap-l1/`. -/
def target_conjecture : Prop :=
  ∀ (K : ℕ) (h : ℕ → ℝ),
    0 ≤ h 0 → h 0 ≤ (1 : ℝ) →
    (∀ j : ℕ, j < K → (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) * h (j + 1) ≤
      (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) * h j + (2 : ℝ)) →
    (((K + 1 : ℕ) : ℝ) * ((K + 2 : ℕ) : ℝ)) * h K ≤ (2 : ℝ) + (2 : ℝ) * (K : ℝ)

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

theorem target_theorem : target_conjecture := by
  intro K h _ h0 hstep
  have hb := telescope_gap K h 1 2 h0 hstep
  simpa only [mul_one, mul_comm (K : ℝ) 2] using hb

#print axioms target_theorem

end SharpBounds
