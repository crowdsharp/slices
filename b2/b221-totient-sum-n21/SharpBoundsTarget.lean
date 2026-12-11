/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/to/b221-totient-sum-n21/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SharpBounds

/-- Summatory Euler Totient Φ(21) = Σ_{k=1}^{21} φ(k) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.Icc 1 21, ((Nat.totient k) : ℝ))

theorem target_bound : target_pred 140 := by
  unfold target_pred
  have h : (∑ k ∈ Finset.Icc 1 21, Nat.totient k) = 140 := by
    decide
  rw [← Nat.cast_sum, h] <;> norm_num

#print axioms target_bound

end SharpBounds
