/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w7/w7-docagne-fib-amplitude/ (exclude .lake/) -/

import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Normalized Amplitude in d'Ocagne's Identity (|F_{n+k}F_{n+1} − F_{n+k+1}F_n| = C · F_k, C = 1) (`w7-docagne-fib-amplitude`):
    Exact amplitude C = 1 across all m ≥ n. -/
def target_pred (C : ℝ) : Prop :=
  (1 : ℝ) ≤ C ∧ ∀ (n k : ℕ), |(Nat.fib (n + k) : ℝ) * (Nat.fib (n + 1) : ℝ) - (Nat.fib (n + k + 1) : ℝ) * (Nat.fib n : ℝ)| ≤ C * (Nat.fib k : ℝ)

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

theorem target_bound : target_pred 1 := by
  refine ⟨le_rfl, ?_⟩
  intro n k
  have h := congrArg (fun z : ℤ => (z : ℝ)) (docagne n k)
  push_cast at h
  rw [h, abs_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ (Nat.fib k : ℝ) from Nat.cast_nonneg _)]
  norm_num

#print axioms target_bound

end SharpBounds
