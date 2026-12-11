/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/b320-stirling2-k8-n22/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Stirling Number S(22, 8) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((1 : ℝ) / ((Nat.factorial 8) : ℝ) * ∑ j ∈ Finset.range (8 + 1), ((-1 : ℝ) ^ (8 - j)) * ((Nat.choose 8 j) : ℝ) * ((j : ℝ) ^ 22))

theorem target_bound : target_pred 1142399079991620 := by
  unfold target_pred
  norm_num [Finset.sum_range_succ, Nat.factorial, Nat.choose]

#print axioms target_bound

end SharpBounds
