/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w7-vandermonde-binomial-convolution`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w7-vandermonde-binomial-convolution/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Vandermonde

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Vandermonde's Binomial Convolution Identity (∑_{k=0}^r C(m, k) C(n, r − k) = C(m + n, r)) (`summit-w7-vandermonde-binomial-convolution`):
    Classical Chu–Vandermonde identity equating the convolution of two binomial rows to the combined binomial coefficient C(m + n, r) for all m, n, r ∈ ℕ. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w7-vandermonde-binomial-convolution/`. -/
def target_conjecture : Prop :=
  ∀ (m n r : ℕ), (Finset.range (r + 1)).sum (fun k => Nat.choose m k * Nat.choose n (r - k)) = Nat.choose (m + n) r

theorem target_theorem : target_conjecture := by
  intro m n r
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

#print axioms target_theorem

end SharpBounds.Summits
