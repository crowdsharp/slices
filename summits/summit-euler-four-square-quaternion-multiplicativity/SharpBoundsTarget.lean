/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-euler-four-square-quaternion-multiplicativity`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-euler-four-square-quaternion-multiplicativity/ (exclude .lake/) -/

import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Specification — Euler's Four-Square Quaternion Norm Identity ((∑_{i=1}⁴ a_i²)(∑_{j=1}⁴ b_j²) = ∑_{k=1}⁴ q_k(a, b)² over Every Commutative Ring) (`summit-euler-four-square-quaternion-multiplicativity`):
    Leonhard Euler (1748) discovered the Hamilton-quaternion bilinear product long before Hamilton (1843), proving that the set of sums of four squares is closed under multiplication over EVERY commutative ring R — reducing Lagrange's Four-Square Theorem purely to primes!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-euler-four-square-quaternion-multiplicativity/`. -/
def target_conjecture : Prop :=
  ∀ {R : Type} [CommRing R] (a0 a1 a2 a3 b0 b1 b2 b3 : R),
    (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2) =
      (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) ^ 2 +
      (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2) ^ 2 +
      (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1) ^ 2 +
      (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) ^ 2

theorem target_theorem : target_conjecture := by
  intro R inst a0 a1 a2 a3 b0 b1 b2 b3
  ring

#print axioms target_theorem

end SharpBounds
