/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w7/w7-fibonacci-sum-sq-ratio/ (exclude .lake/) -/

import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Ratio of Fibonacci Sum of Squares to F_n F_{n+1} (Exact C = 1) (`w7-fibonacci-sum-sq-ratio`):
    Exact golden-rectangle area identity ratio C = 1 for all n ∈ ℕ. -/
def target_pred (C : ℝ) : Prop :=
  C ≤ 1 ∧ ∀ (n : ℕ), C * ((Nat.fib n * Nat.fib (n + 1) : ℕ) : ℝ) ≤ ((Finset.range (n + 1)).sum (fun k => (Nat.fib k) ^ 2) : ℝ)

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

theorem target_bound : target_pred 1 := by
  refine ⟨le_rfl, ?_⟩
  intro n
  have h := congrArg (fun x : ℕ => (x : ℝ)) (fib_square_sum n)
  push_cast at h ⊢
  rw [one_mul]
  exact le_of_eq (by simpa only [Nat.cast_sum] using h.symm)

#print axioms target_bound

end SharpBounds
