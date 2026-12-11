/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w6-cassini-fibonacci-determinant`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w6-cassini-fibonacci-determinant/ (exclude .lake/) -/

import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Cassini's Fibonacci Identity (F_{n+1} F_{n−1} − F_n² = (−1)^n for All n ≥ 1) (`summit-w6-cassini-fibonacci-determinant`):
    Giovanni Domenico Cassini (1680) proved that consecutive Fibonacci numbers satisfy the exact SL₂(ℤ) determinant identity F_{n+1} F_{n−1} − F_n² = (−1)^n, immediately proving gcd(F_n, F_{n+1}) = 1 for all n. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w6-cassini-fibonacci-determinant/`. -/
def target_conjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (Nat.fib (n + 1) : ℤ) * (Nat.fib (n - 1) : ℤ) - (Nat.fib n : ℤ) ^ 2 = (-1 : ℤ) ^ n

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

theorem target_theorem : target_conjecture := cassini

#print axioms target_theorem

end SharpBounds.Summits
