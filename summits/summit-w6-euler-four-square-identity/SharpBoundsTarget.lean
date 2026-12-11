/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w6-euler-four-square-identity`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w6-euler-four-square-identity/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Euler's Four-Square Multiplicative Identity (Norm Multiplicativity of Quaternions ℍ) (`summit-w6-euler-four-square-identity`):
    Leonhard Euler (1748) proved that the product of two sums of four squares is again a sum of four squares — expressing N(q₁ q₂) = N(q₁) N(q₂) in Hamilton's quaternions and reducing Lagrange's Four-Square Theorem to prime numbers. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w6-euler-four-square-identity/`. -/
def target_conjecture : Prop :=
  ∀ (a1 a2 a3 a4 b1 b2 b3 b4 : ℝ),
    (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2) =
      (a1 * b1 - a2 * b2 - a3 * b3 - a4 * b4) ^ 2 +
      (a1 * b2 + a2 * b1 + a3 * b4 - a4 * b3) ^ 2 +
      (a1 * b3 - a2 * b4 + a3 * b1 + a4 * b2) ^ 2 +
      (a1 * b4 + a2 * b3 - a3 * b2 + a4 * b1) ^ 2

theorem target_theorem : target_conjecture := by
  intro a b c d e f g h
  ring

#print axioms target_theorem

end SharpBounds.Summits
