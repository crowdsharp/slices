/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w8-lucas-fibonacci-cassini-identity`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w8-lucas-fibonacci-cassini-identity/ (exclude .lake/) -/

import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Cassini's Determinant Identity for Fibonacci Numbers (F_{n+1} F_{n−1} − F_n² = (−1)^n) (`summit-w8-lucas-fibonacci-cassini-identity`):
    Discovered by Giovanni Domenico Cassini (1680): for every n ≥ 1, the Fibonacci determinant F_{n+1} F_{n−1} − F_n² alternates between +1 and −1. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w8-lucas-fibonacci-cassini-identity/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ), (Nat.fib (n + 2) : ℤ) * (Nat.fib n : ℤ) - (Nat.fib (n + 1) : ℤ) ^ 2 = (-1 : ℤ) ^ (n + 1)

theorem target_theorem : target_conjecture := by
  intro k
  induction k with
  | zero => norm_num [Nat.fib_add_two]
  | succ k ih =>
    rw [show k.succ + 2 = (k + 1) + 2 by rfl, Nat.fib_add_two, Nat.cast_add]
    rw [show (-1 : ℤ) ^ (k.succ + 1) = (-1 : ℤ) ^ (k + 1) * (-1) from pow_succ _ _]
    rw [← ih]
    rw [Nat.fib_add_two (n := k), Nat.cast_add]
    ring

#print axioms target_theorem

end SharpBounds.Summits
