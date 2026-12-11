/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-hockey-stick-rising-binomial-all-n-r`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-hockey-stick-rising-binomial-all-n-r/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Specification — Pascal's Hockey-Stick Diagonal Summation Theorem (∑_{k=0}^n C(k, r) = C(n + 1, r + 1) for All n, r ∈ ℕ) (`summit-hockey-stick-rising-binomial-all-n-r`):
    Summing down any diagonal column r of Pascal's triangle from k = 0 to n telescopes via C(k + 1, r + 1) − C(k, r + 1) = C(k, r) directly to the hockey-stick blade C(n + 1, r + 1)!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-hockey-stick-rising-binomial-all-n-r/`. -/
def target_conjecture : Prop :=
  ∀ n r : ℕ, ∑ k ∈ Finset.range (n + 1), Nat.choose k r = Nat.choose (n + 1) (r + 1)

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

end SharpBounds
