/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w7-d-ocagne-fibonacci-identity`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w7-d-ocagne-fibonacci-identity/ (exclude .lake/) -/

import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — d'Ocagne's Fibonacci Identity (F_m F_{n+1} − F_{m+1} F_n = (−1)^n F_{m−n}) (`summit-w7-d-ocagne-fibonacci-identity`):
    Two-variable determinant identity generalizing Cassini's identity (m = n): for all m ≥ n, F_m F_{n+1} − F_{m+1} F_n = (−1)^n F_{m−n}. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w7-d-ocagne-fibonacci-identity/`. -/
def target_conjecture : Prop :=
  ∀ (n k : ℕ), ((Nat.fib (n + k) : ℤ) * (Nat.fib (n + 1) : ℤ) - (Nat.fib (n + k + 1) : ℤ) * (Nat.fib n : ℤ)) =
    ((-1 : ℤ) ^ n) * (Nat.fib k : ℤ)

private theorem docagne (n k : ℕ) :
    (Nat.fib (n + k) : ℤ) * (Nat.fib (n + 1) : ℤ) -
      (Nat.fib (n + k + 1) : ℤ) * (Nat.fib n : ℤ) = (-1 : ℤ) ^ n * (Nat.fib k : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n.succ + k = n + k + 1 by omega]
    change (Nat.fib (n + k + 1) : ℤ) * (Nat.fib (n + 2) : ℤ) -
      (Nat.fib (n + k + 2) : ℤ) * (Nat.fib (n + 1) : ℤ) =
        (-1 : ℤ) ^ (n + 1) * (Nat.fib k : ℤ)
    rw [Nat.fib_add_two (n := n), Nat.fib_add_two (n := n + k), Nat.cast_add, Nat.cast_add]
    rw [pow_succ (-1 : ℤ) n]
    calc
      _ = -((Nat.fib (n + k) : ℤ) * (Nat.fib (n + 1) : ℤ) -
        (Nat.fib (n + k + 1) : ℤ) * (Nat.fib n : ℤ)) := by ring
      _ = _ := by rw [ih]; ring

theorem target_theorem : target_conjecture := docagne

#print axioms target_theorem

end SharpBounds.Summits
