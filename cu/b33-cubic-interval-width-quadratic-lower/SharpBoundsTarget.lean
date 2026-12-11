/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/cu/b33-cubic-interval-width-quadratic-lower/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Cubic Interval Length Lower Coefficient (n + 1)³ − n³ ≥ C · n² for All n ≥ 1 (`(n + 1)^3 - n^3 >= C * n^2 + 1  for all n >= 1  (sharp infimum C = 3)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → C * (n : ℝ) ^ 2 < (((n + 1) ^ 3 - n ^ 3 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds

theorem cubicIntervalWidth (n : ℕ) :
    (3 : ℝ) * (n : ℝ) ^ 2 < (((n + 1) ^ 3 - n ^ 3 : ℕ) : ℝ) := by
  have h : n ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ n) 3
  rw [Nat.cast_sub h]
  push_cast
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith only [hn]

theorem target_bound : target_pred 3 := fun n _ => cubicIntervalWidth n

end SharpBounds
