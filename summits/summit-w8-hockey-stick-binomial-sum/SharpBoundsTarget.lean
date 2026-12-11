/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w8-hockey-stick-binomial-sum`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w8-hockey-stick-binomial-sum/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Hockey-Stick Binomial Summation Identity (∑_{i=r}^n C(i, r) = C(n + 1, r + 1)) (`summit-w8-hockey-stick-binomial-sum`):
    Classical diagonal summation identity of Pascal's triangle: summing C(i, r) from i = r to n yields C(n + 1, r + 1) for all n, r ∈ ℕ. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w8-hockey-stick-binomial-sum/`. -/
def target_conjecture : Prop :=
  ∀ (n r : ℕ), (Finset.range (n + 1)).sum (fun i => Nat.choose i r) = Nat.choose (n + 1) (r + 1)

theorem target_theorem : target_conjecture := by
  intro n r
  induction n with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one]
    cases r <;> simp [Nat.choose_succ_succ]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
    exact Nat.add_comm _ _

#print axioms target_theorem

end SharpBounds.Summits
