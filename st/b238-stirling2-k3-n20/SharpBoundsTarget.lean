/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/b238-stirling2-k3-n20/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

namespace SharpBounds

/-- Stirling Number of the Second Kind S(20, 3) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((1 : ℝ) / ((Nat.factorial 3) : ℝ) * ∑ j ∈ Finset.range (3 + 1), ((-1 : ℝ) ^ (3 - j)) * ((Nat.choose 3 j) : ℝ) * ((j : ℝ) ^ 20))

theorem target_bound : target_pred 580606446 := by
  unfold target_pred
  norm_num [Finset.sum_range_succ, Nat.factorial, Nat.choose]

#print axioms target_bound

end SharpBounds
