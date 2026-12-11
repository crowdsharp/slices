/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w6-fibonacci-prefix-sum-identity`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w6-fibonacci-prefix-sum-identity/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Fib.Basic

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Fibonacci Prefix-Sum Identity (∑_{k=0}^n F_k = F_{n+2} − 1 for All n ∈ ℕ) (`summit-w6-fibonacci-prefix-sum-identity`):
    Exact telescoping summation of the Fibonacci sequence ∑_{k=0}^n F_k = F_{n+2} − 1, underpinning Zeckendorf's greedy representation theorem. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w6-fibonacci-prefix-sum-identity/`. -/
def target_conjecture : Prop :=
  ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), Nat.fib k) + 1 = Nat.fib (n + 2)

private theorem fib_prefix (n : ℕ) : (∑ k ∈ Finset.range (n + 1), Nat.fib k) + 1 = Nat.fib (n + 2) := by
  induction n with
  | zero => simp [Nat.fib_add_two]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := Nat.fib_add_two (n := n + 1)
    change Nat.fib (n + 1 + 2) = Nat.fib (n + 1) + Nat.fib (n + 2) at h
    omega

theorem target_theorem : target_conjecture := fib_prefix

#print axioms target_theorem

end SharpBounds.Summits
