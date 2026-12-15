import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w12-frank-wolfe-all-horizon-primal-gap-l10`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w12-frank-wolfe-all-horizon-primal-gap-l10/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Summit (`summit-w12-frank-wolfe-all-horizon-primal-gap-l10`, `S-2220`):
    Frank–Wolfe All-Horizon Conditional-Gradient Primal-Gap Telescoping Theorem (Curvature C_f = 10).
    Establishes the exact all-horizon conditional-gradient primal suboptimality bound h_K ≤ (2 + 20K)/((K+1)(K+2)) for curvature C_f = 10 and step sizes γ_j = 2/(j+2).
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w12-frank-wolfe-all-horizon-primal-gap-l10/`. -/
def target_conjecture : Prop :=
  ∀ (K : ℕ) (h : ℕ → ℝ),
    0 ≤ h 0 → h 0 ≤ (1 : ℝ) →
    (∀ j : ℕ, j < K → (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) * h (j + 1) ≤
      (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) * h j + (20 : ℝ)) →
    (((K + 1 : ℕ) : ℝ) * ((K + 2 : ℕ) : ℝ)) * h K ≤ (2 : ℝ) + (20 : ℝ) * (K : ℝ)

theorem target_theorem : target_conjecture := by
  intro K h _ hinit hrec
  induction K with
  | zero =>
    norm_num
    linarith only [hinit]
  | succ K ih =>
    have hprev := ih fun j hj => hrec j (by omega)
    have hstep := hrec K (by omega)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_succ] at hprev hstep ⊢
    nlinarith only [hprev, hstep]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
