/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w8-weighted-am-gm-two-term`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w8-weighted-am-gm-two-term/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Young's Product Inequality (a²/2 + b²/2 ≥ ab and Cube-Weighted a³/3 + 2 b^{3/2}/3 ≥ a b) (`summit-w8-weighted-am-gm-two-term`):
    Proved by W. H. Young (1912): for conjugate exponents 1/p + 1/q = 1 and a, b ≥ 0, a^p/p + b^q/q ≥ a b, underpinning Hölder's inequality. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w8-weighted-am-gm-two-term/`. -/
def target_conjecture : Prop :=
  ∀ (a c : ℝ), 0 ≤ a → 0 ≤ c → 3 * a * c ^ 2 ≤ a ^ 3 + 2 * c ^ 3



theorem target_theorem : target_conjecture  := by
  intro a c ha hc
  have h : (0:ℝ) ≤ a+2*c := by positivity
  nlinarith only [mul_nonneg (sq_nonneg (a-c)) h]

end SharpBounds.Summits

#print axioms SharpBounds.Summits.target_theorem
