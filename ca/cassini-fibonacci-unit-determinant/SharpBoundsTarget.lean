/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ca/cassini-fibonacci-unit-determinant/ (exclude .lake/) -/

import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Absolute Cassini Fibonacci Determinant |F_{n+1} F_{n−1} − F_n²| = 1 for All n ≥ 1 (`cassini-fibonacci-unit-determinant`):
    Universal constant magnitude 1 of Cassini's Fibonacci determinant F_{n+1} F_{n−1} − F_n². -/
def target_prop (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    |(((Nat.fib (n + 1) : ℤ) * (Nat.fib (n - 1) : ℤ) - (Nat.fib n : ℤ) ^ 2 : ℤ) : ℝ)| ≤ C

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

theorem target_bound : target_prop 1 := by
  intro n hn
  rw [cassini n hn, Int.cast_pow]
  norm_num [abs_pow]

#print axioms target_bound

end SharpBounds
