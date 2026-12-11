/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/si/b215-sigma9-n17/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SharpBounds

/-- Divisor Power Sum σ₉(n) at n = 17 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ d ∈ Nat.divisors 17, ((d : ℝ) ^ 9))

theorem target_bound : target_pred 118587876498 := by
  unfold target_pred
  have h : (∑ d ∈ Nat.divisors 17, d ^ 9) = 118587876498 := by
    decide
  have hr : (∑ d ∈ Nat.divisors 17, (d : ℝ) ^ 9) = 118587876498 := by
    exact_mod_cast h
  rw [hr] <;> norm_num

#print axioms target_bound

end SharpBounds
