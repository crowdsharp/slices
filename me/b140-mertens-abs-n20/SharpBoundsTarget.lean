/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/me/b140-mertens-abs-n20/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SharpBounds

/-- Mertens Function |M(20)| Upper Bound (N = 20). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (|(∑ n ∈ Finset.Icc 1 20, (ArithmeticFunction.moebius n : ℤ))| : ℝ) ≤ C

set_option maxRecDepth 4096 in
theorem target_bound : target_pred 3 := by
  unfold target_pred
  have h0 : (∑ k ∈ Finset.Icc 1 20, ArithmeticFunction.moebius k) = (-3) := by
    decide +kernel
  rw [← Int.cast_sum, h0]
  norm_num

#print axioms target_bound

end SharpBounds
