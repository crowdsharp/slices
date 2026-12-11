/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w6-bernoulli-inequality-all-n`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w6-bernoulli-inequality-all-n/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Bernoulli's Inequality ((1 + x)^n ≥ 1 + n x for All n ∈ ℕ and x ≥ −1) (`summit-w6-bernoulli-inequality-all-n`):
    Classical first-order convexity bound (1 + x)^n ≥ 1 + n x valid for every n ∈ ℕ and every real x ≥ −1, powering exponential limits and binomial tail estimates. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w6-bernoulli-inequality-all-n/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (x : ℝ), -1 ≤ x → 1 + (n : ℝ) * x ≤ (1 + x) ^ n



theorem target_theorem : target_conjecture  := by
  intro n x hx
  exact one_add_mul_le_pow (by linarith only [hx]) n

end SharpBounds.Summits

#print axioms SharpBounds.Summits.target_theorem
