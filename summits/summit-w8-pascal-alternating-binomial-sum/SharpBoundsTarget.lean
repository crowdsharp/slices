/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w8-pascal-alternating-binomial-sum`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w8-pascal-alternating-binomial-sum/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Int.Basic

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Pascal's Alternating Binomial Sum Identity (∑_{k=0}^n (−1)^k C(n, k) = 0 for n ≥ 1) (`summit-w8-pascal-alternating-binomial-sum`):
    Classical alternating row-sum identity of Pascal's triangle: for every n ≥ 1, the number of even-sized subsets of an n-element set equals the number of odd-sized subsets. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w8-pascal-alternating-binomial-sum/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ), 1 ≤ n → (Finset.range (n + 1)).sum (fun k => (-1 : ℤ) ^ k * (Nat.choose n k : ℤ)) = 0

theorem target_theorem : target_conjecture := by
  intro n hn
  have h := add_pow (-1 : ℤ) 1 n
  have hp : n ≠ 0 := by omega
  simpa only [neg_add_cancel, zero_pow hp, one_pow, mul_one] using h.symm

#print axioms target_theorem

end SharpBounds.Summits
