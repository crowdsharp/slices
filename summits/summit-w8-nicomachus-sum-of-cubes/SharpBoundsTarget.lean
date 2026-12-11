/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w8-nicomachus-sum-of-cubes`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w8-nicomachus-sum-of-cubes/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Nicomachus's Sum-of-Cubes Theorem (4 ∑_{k=0}^n k³ = n² (n + 1)²) (`summit-w8-nicomachus-sum-of-cubes`):
    Recorded by Nicomachus of Gerasa (c. 100 CE): the sum of the first n cubes equals the square of the n-th triangular number, 4 ∑_{k=0}^n k³ = n² (n + 1)². 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w8-nicomachus-sum-of-cubes/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ), 4 * (Finset.range (n + 1)).sum (fun k => k ^ 3) = n ^ 2 * (n + 1) ^ 2

private theorem nicomachus (n : ℕ) :
    4 * (∑ k ∈ Finset.range (n+1), k^3) = n^2*(n+1)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

theorem target_theorem : target_conjecture  := by
  exact nicomachus

end SharpBounds.Summits

#print axioms SharpBounds.Summits.target_theorem
