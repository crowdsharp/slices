/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fi/b184-fib-sum-sq-n26/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Fibonacci Sum of Squares ∑_{k≤26} F_k² (n = 26). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 26, (Nat.fib k) ^ 2 : ℕ) : ℝ)

private theorem sum_fib_sq (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (Nat.fib k) ^ 2) = Nat.fib n * Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.fib_add_two (n := n)]
    ring

theorem target_bound : target_pred 23843770274 := by
  unfold target_pred
  rw [sum_fib_sq]
  norm_num

#print axioms target_bound

end SharpBounds
