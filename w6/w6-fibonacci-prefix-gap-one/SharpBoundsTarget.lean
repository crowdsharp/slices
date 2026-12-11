/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w6/w6-fibonacci-prefix-gap-one/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Fibonacci Prefix-Sum Gap (F_{n+2} − ∑_{k=0}^n F_k = C = 1) (`w6-fibonacci-prefix-gap-one`):
    Exact constant gap 1 between F_{n+2} and the sum of all earlier Fibonacci numbers. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, C ≤ (Nat.fib (n + 2) : ℝ) - (∑ k ∈ Finset.range (n + 1), (Nat.fib k : ℝ))

private theorem fib_prefix (n : ℕ) : (∑ k ∈ Finset.range (n + 1), Nat.fib k) + 1 = Nat.fib (n + 2) := by
  induction n with
  | zero => simp [Nat.fib_add_two]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := Nat.fib_add_two (n := n + 1)
    change Nat.fib (n + 1 + 2) = Nat.fib (n + 1) + Nat.fib (n + 2) at h
    omega

theorem target_bound : target_pred 1 := by
  refine ⟨by norm_num, ?_⟩
  intro n
  have h := congrArg (fun x : ℕ => (x : ℝ)) (fib_prefix n)
  rw [Nat.cast_add, Nat.cast_sum, Nat.cast_one] at h
  linarith

#print axioms target_bound

end SharpBounds
