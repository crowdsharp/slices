/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w8-bernoulli-power-inequality-nat`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w8-bernoulli-power-inequality-nat/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Bernoulli's Inequality ((1 + x)^n ≥ 1 + n x for All x ≥ −1 and n ∈ ℕ) (`summit-w8-bernoulli-power-inequality-nat`):
    Proved by Jacob Bernoulli (1689): for every real x ≥ −1 and natural number n ∈ ℕ, (1 + x)^n ≥ 1 + n x. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w8-bernoulli-power-inequality-nat/`. -/
def target_conjecture : Prop :=
  ∀ (x : ℝ), -1 ≤ x → ∀ (n : ℕ), 1 + (n : ℝ) * x ≤ (1 + x) ^ n

theorem target_theorem : target_conjecture := by
  intro x hx n
  exact one_add_mul_le_pow (le_trans (by norm_num : (-2 : ℝ) ≤ -1) hx) n

#print axioms target_theorem

end SharpBounds.Summits
