/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/di/b201-divisor-sq-sum-n100/ (exclude .lake/) -/

import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Ramanujan–Wilson Divisor-Square Sum ∑_{n≤100} d(n)² (N = 100). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ n ∈ Finset.Icc 1 100, (Nat.divisors n).card ^ 2 : ℕ) : ℝ)

set_option maxRecDepth 4096 in
theorem target_bound : target_pred 3046 := by
  unfold target_pred
  have h : (∑ n ∈ Finset.Icc 1 100, (Nat.divisors n).card ^ 2 : ℕ) = 3046 := by
    decide +kernel
  rw [h]
  norm_num

#print axioms target_bound

end SharpBounds
