/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w6/w6-odd-sum-square-ratio-one/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Odd-Prefix-Sum to Square Ratio ((∑_{k=0}^{n−1} (2k + 1)) / n² = C = 1) (`w6-odd-sum-square-ratio-one`):
    Exact constant 1 equating the sum of the first n odd integers to n². -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    C * ((n : ℝ) ^ 2) ≤ ((∑ k ∈ Finset.range n, (2 * k + 1) : ℕ) : ℝ)

private theorem odd_sum (n : ℕ) : (∑ k ∈ Finset.range n, (2 * k + 1)) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem target_bound : target_pred 1 := by
  refine ⟨by norm_num, ?_⟩
  intro n hn
  rw [one_mul, odd_sum, Nat.cast_pow]

#print axioms target_bound

end SharpBounds
