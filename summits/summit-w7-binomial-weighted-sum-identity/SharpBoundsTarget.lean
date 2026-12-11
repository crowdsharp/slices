/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w7-binomial-weighted-sum-identity`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w7-binomial-weighted-sum-identity/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Sum

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Weighted Binomial Sum Identity (∑_{k=0}^n k C(n, k) = n · 2^{n−1}) (`summit-w7-binomial-weighted-sum-identity`):
    Exact first moment of the binomial distribution: summing k C(n, k) over 0 ≤ k ≤ n equals n · 2^{n−1} for every n ≥ 1. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w7-binomial-weighted-sum-identity/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ), 1 ≤ n → (Finset.range (n + 1)).sum (fun k => k * Nat.choose n k) = n * 2 ^ (n - 1)

theorem target_theorem : target_conjecture := by
  intro n hn
  exact Nat.sum_range_mul_choose n

#print axioms target_theorem

end SharpBounds.Summits
