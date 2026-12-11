/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/to/b221-totient-sum-n12/ (exclude .lake/) -/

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

/-- Summatory Euler Totient Φ(12) = Σ_{k=1}^{12} φ(k) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.Icc 1 12, ((Nat.totient k) : ℝ))

theorem target_bound : target_pred 46 := by
  unfold target_pred
  have h : (∑ k ∈ Finset.Icc 1 12, Nat.totient k) = 46 := by
    decide
  rw [← Nat.cast_sum, h] <;> norm_num

#print axioms target_bound

end SharpBounds
