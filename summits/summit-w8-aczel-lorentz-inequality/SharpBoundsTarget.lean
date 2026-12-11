/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w8-aczel-lorentz-inequality`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w8-aczel-lorentz-inequality/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Aczél's Hyperbolic Cauchy Inequality ((a₀² − a₁²)(b₀² − b₁²) ≤ (a₀b₀ − a₁b₁)²) (`summit-w8-aczel-lorentz-inequality`):
    Proved by János Aczél (1956): in Minkowski/Lorentzian signature (+, −, ..., −), timelike vectors satisfy the reversed Cauchy–Schwarz inequality (a₀² − ∑ a_i²)(b₀² − ∑ b_i²) ≤ (a₀b₀ − ∑ a_i b_i)². 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w8-aczel-lorentz-inequality/`. -/
def target_conjecture : Prop :=
  ∀ (a0 a1 b0 b1 : ℝ), (a0 ^ 2 - a1 ^ 2) * (b0 ^ 2 - b1 ^ 2) ≤ (a0 * b0 - a1 * b1) ^ 2



theorem target_theorem : target_conjecture  := by
  intro a0 a1 b0 b1
  nlinarith only [sq_nonneg (a0*b1-a1*b0)]

end SharpBounds.Summits

#print axioms SharpBounds.Summits.target_theorem
