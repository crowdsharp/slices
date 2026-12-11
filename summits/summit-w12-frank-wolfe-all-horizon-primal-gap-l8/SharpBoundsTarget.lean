/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w12-frank-wolfe-all-horizon-primal-gap-l8`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w12-frank-wolfe-all-horizon-primal-gap-l8/ (exclude .lake/) -/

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

/-- Classical ∀n Capstone Summit (`summit-w12-frank-wolfe-all-horizon-primal-gap-l8`, `S-2218`):
    Frank–Wolfe All-Horizon Conditional-Gradient Primal-Gap Telescoping Theorem (Curvature C_f = 8).
    Establishes the exact all-horizon conditional-gradient primal suboptimality bound h_K ≤ (2 + 16K)/((K+1)(K+2)) for curvature C_f = 8 and step sizes γ_j = 2/(j+2).
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w12-frank-wolfe-all-horizon-primal-gap-l8/`. -/
def target_conjecture : Prop :=
  ∀ (K : ℕ) (h : ℕ → ℝ),
    0 ≤ h 0 → h 0 ≤ (1 : ℝ) →
    (∀ j : ℕ, j < K → (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) * h (j + 1) ≤
      (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) * h j + (16 : ℝ)) →
    (((K + 1 : ℕ) : ℝ) * ((K + 2 : ℕ) : ℝ)) * h K ≤ (2 : ℝ) + (16 : ℝ) * (K : ℝ)

theorem target_theorem : target_conjecture := by
  intro K h _ h0 hs
  have hh := weighted_gap h _ _ K h0 hs
  norm_num at hh ⊢
  exact hh

end SharpBounds

#print axioms SharpBounds.target_theorem
