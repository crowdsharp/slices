/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w7-fibonacci-sum-of-squares`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w7-fibonacci-sum-of-squares/ (exclude .lake/) -/

import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Fibonacci Sum of Squares Identity (∑_{k=0}^n F_k² = F_n · F_{n+1}) (`summit-w7-fibonacci-sum-of-squares`):
    Geometric golden-rectangle tiling identity: the sum of squares of the first n Fibonacci numbers equals the product F_n · F_{n+1} for all n ∈ ℕ. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w7-fibonacci-sum-of-squares/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ), (Finset.range (n + 1)).sum (fun k => (Nat.fib k) ^ 2) = Nat.fib n * Nat.fib (n + 1)

private theorem fib_square_step (n : ℕ) :
    Nat.fib n * Nat.fib (n + 1) + (Nat.fib (n + 1)) ^ 2 =
      Nat.fib (n + 1) * Nat.fib (n + 2) := by
  rw [Nat.fib_add_two (n := n)]
  ring

private theorem fib_square_sum (n : ℕ) :
    (Finset.range (n + 1)).sum (fun k => (Nat.fib k) ^ 2) =
      Nat.fib n * Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    exact fib_square_step n

theorem target_theorem : target_conjecture := fib_square_sum

#print axioms target_theorem

end SharpBounds.Summits
