/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fu/b230-fuss-cat-5-n14/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

namespace SharpBounds

/-- 5-ary Fuss–Catalan Number C^(5)_14 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (5 * 14) 14) : ℝ) / ((4 * 14 + 1) : ℝ))

theorem target_bound : target_pred 3390416787880 := by
  unfold target_pred
  rw [show Nat.choose (5 * 14) 14 = 193253756909160 from by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl]
  norm_num

#print axioms target_bound

end SharpBounds
