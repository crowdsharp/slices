/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-cassini-catalan-fibonacci-determinant-all-n`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-cassini-catalan-fibonacci-determinant-all-n/ (exclude .lake/) -/

import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Specification — Cassini's Fibonacci Determinant Identity (F_{n+1} F_{n−1} − F_n² = (−1)^n) & Consecutive Coprimality (`summit-cassini-catalan-fibonacci-determinant-all-n`):
    Because [[1, 1], [1, 0]]^n = [[F_{n+1}, F_n], [F_n, F_{n−1}]] has determinant (−1)^n, every triple of consecutive Fibonacci numbers satisfies F_{n+1} F_{n−1} − F_n² = (−1)^n, immediately proving gcd(F_{n+1}, F_n) = 1 for ALL n ∈ ℕ!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-cassini-catalan-fibonacci-determinant-all-n/`. -/
def target_conjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ((Nat.fib (n + 1) : ℤ) * (Nat.fib (n - 1) : ℤ) - (Nat.fib n : ℤ) ^ 2 = (-1 : ℤ) ^ n) ∧
    Nat.Coprime (Nat.fib (n + 1)) (Nat.fib n)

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

theorem target_theorem : target_conjecture := by
  intro n hn
  exact ⟨cassini n hn, (Nat.fib_coprime_fib_succ n).symm⟩

#print axioms target_theorem

end SharpBounds
