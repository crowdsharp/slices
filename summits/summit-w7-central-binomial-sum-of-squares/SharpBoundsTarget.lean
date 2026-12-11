/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w7-central-binomial-sum-of-squares`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w7-central-binomial-sum-of-squares/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Vandermonde

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Sum of Squared Binomial Coefficients (∑_{k=0}^n C(n, k)² = C(2n, n)) (`summit-w7-central-binomial-sum-of-squares`):
    Special case m = r = n of Chu–Vandermonde with symmetry C(n, n − k) = C(n, k): the squared ℓ²-norm of row n of Pascal's triangle equals the central binomial coefficient C(2n, n). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w7-central-binomial-sum-of-squares/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ), (Finset.range (n + 1)).sum (fun k => (Nat.choose n k) ^ 2) = Nat.choose (2 * n) n

theorem target_theorem : target_conjecture := Nat.sum_range_choose_sq

#print axioms target_theorem

end SharpBounds.Summits
