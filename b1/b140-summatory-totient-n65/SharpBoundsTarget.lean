/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/su/b140-summatory-totient-n65/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Summatory Totient Φ(65) = ∑_{n≤65} φ(n) Lower Bound (N = 65). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ n ∈ Finset.Icc 1 65, Nat.totient n : ℕ) : ℝ)

set_option maxRecDepth 4096 in
theorem target_bound : target_pred 1308 := by
  have h : (∑ n ∈ Finset.Icc 1 65, Nat.totient n : ℕ) = 1308 := by
    decide +kernel
  unfold target_pred
  rw [h] <;> norm_num

#print axioms target_bound

end SharpBounds
