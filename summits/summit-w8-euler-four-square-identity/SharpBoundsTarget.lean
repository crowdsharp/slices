/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w8-euler-four-square-identity`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w8-euler-four-square-identity/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Euler's Four-Square Identity (Quaternion Norm Multiplicativity) (`summit-w8-euler-four-square-identity`):
    Proved by Leonhard Euler (1748): the product of two sums of four squares is again a sum of four squares, expressing norm multiplicativity of Hamilton's quaternions and powering Lagrange's Four-Square Theorem. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w8-euler-four-square-identity/`. -/
def target_conjecture : Prop :=
  ∀ (a1 a2 a3 a4 b1 b2 b3 b4 : ℝ),
    (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2) =
      (a1 * b1 - a2 * b2 - a3 * b3 - a4 * b4) ^ 2 +
      (a1 * b2 + a2 * b1 + a3 * b4 - a4 * b3) ^ 2 +
      (a1 * b3 - a2 * b4 + a3 * b1 + a4 * b2) ^ 2 +
      (a1 * b4 + a2 * b3 - a3 * b2 + a4 * b1) ^ 2



theorem target_theorem : target_conjecture  := by
  intro a1 a2 a3 a4 b1 b2 b3 b4
  ring

end SharpBounds.Summits

#print axioms SharpBounds.Summits.target_theorem
