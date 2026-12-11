/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/b239-stirling2-k4-n20/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

namespace SharpBounds

/-- Stirling Number of the Second Kind S(20, 4) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((1 : ℝ) / ((Nat.factorial 4) : ℝ) * ∑ j ∈ Finset.range (4 + 1), ((-1 : ℝ) ^ (4 - j)) * ((Nat.choose 4 j) : ℝ) * ((j : ℝ) ^ 20))

theorem target_bound : target_pred 45232115901 := by
  unfold target_pred
  norm_num [Finset.sum_range_succ, Nat.factorial, Nat.choose]

#print axioms target_bound

end SharpBounds
