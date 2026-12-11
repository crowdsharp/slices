/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fu/b314-fuss-cat-7-n17/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

namespace SharpBounds

/-- 7-ary Fuss–Catalan C^(7)_17 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (7 * 17) 17) : ℝ) / ((6 * 17 + 1) : ℝ))

theorem target_bound : target_pred 1582638261961640247 := by
  unfold target_pred
  rw [show Nat.choose (7 * 17) 17 = 163011740982048945441 from by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl]
  norm_num

#print axioms target_bound

end SharpBounds
