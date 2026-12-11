/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w6/w6-cassini-unit-modulus-cap/ (exclude .lake/) -/

import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Cassini Fibonacci Determinant Magnitude Ceiling (|F_{n+1} F_{n−1} − F_n²| ≤ C = 1) (`w6-cassini-unit-modulus-cap`):
    Exact unit magnitude ceiling 1 on the Cassini Fibonacci determinant across all n ≥ 1. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    |((Nat.fib (n + 1) : ℝ) * (Nat.fib (n - 1) : ℝ) - (Nat.fib n : ℝ) ^ 2)| ≤ C

private theorem cassini_succ (k : ℕ) :
    (Nat.fib (k + 2) : ℤ) * (Nat.fib k : ℤ) - (Nat.fib (k + 1) : ℤ) ^ 2 = (-1 : ℤ) ^ (k + 1) := by
  induction k with
  | zero => norm_num [Nat.fib_add_two]
  | succ k ih =>
    rw [show k.succ + 2 = (k + 1) + 2 by rfl, Nat.fib_add_two, Nat.cast_add]
    rw [show (-1 : ℤ) ^ (k.succ + 1) = (-1 : ℤ) ^ (k + 1) * (-1) from pow_succ _ _]
    rw [← ih]
    rw [Nat.fib_add_two (n := k), Nat.cast_add]
    ring

private theorem cassini (n : ℕ) (hn : 1 ≤ n) :
    (Nat.fib (n + 1) : ℤ) * (Nat.fib (n - 1) : ℤ) - (Nat.fib n : ℤ) ^ 2 = (-1 : ℤ) ^ n := by
  cases n with
  | zero => omega
  | succ k => simpa only [Nat.succ_sub_one] using cassini_succ k

theorem target_bound : target_pred 1 := by
  refine ⟨by norm_num, ?_⟩
  intro n hn
  have h := congrArg (fun z : ℤ => (z : ℝ)) (cassini n hn)
  push_cast at h
  rw [h]
  norm_num [abs_pow]

#print axioms target_bound

end SharpBounds
