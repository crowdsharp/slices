/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w8-faulhaber-sum-of-fourth-powers`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w8-faulhaber-sum-of-fourth-powers/ (exclude .lake/) -/

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Faulhaber's Fourth-Power Summation Identity (30 ∑_{k=0}^n k⁴ = n(n+1)(2n+1)(3n²+3n−1)) (`summit-w8-faulhaber-sum-of-fourth-powers`):
    Classical Faulhaber–Bernoulli power-sum formula for fourth powers: 30 ∑_{k=0}^n k⁴ = n(n+1)(2n+1)(3n²+3n−1) for all n ∈ ℕ. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w8-faulhaber-sum-of-fourth-powers/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ),
    30 * (Finset.range (n + 1)).sum (fun k => (k : ℤ) ^ 4) =
      (n : ℤ) * (n + 1) * (2 * n + 1) * (3 * (n : ℤ) ^ 2 + 3 * n - 1)

theorem target_theorem : target_conjecture := by
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

#print axioms target_theorem

end SharpBounds.Summits
