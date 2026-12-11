/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/la/b348-lah-k2-n19/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

namespace SharpBounds

/-- Unsigned Lah Number L(19, 2) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (19 - 1) (2 - 1)) : ℝ) * ((Nat.factorial 19) : ℝ) / ((Nat.factorial 2) : ℝ))

theorem target_bound : target_pred 1094805903679488000 := by
  norm_num [target_pred, Nat.choose_one_right, Nat.factorial]

#print axioms target_bound

end SharpBounds
