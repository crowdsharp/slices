/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/b319-stirling2-k7-n24/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Stirling Number S(24, 7) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((1 : ℝ) / ((Nat.factorial 7) : ℝ) * ∑ j ∈ Finset.range (7 + 1), ((-1 : ℝ) ^ (7 - j)) * ((Nat.choose 7 j) : ℝ) * ((j : ℝ) ^ 24))

theorem target_bound : target_pred 31677463851804540 := by
  unfold target_pred
  norm_num [Finset.sum_range_succ, Nat.factorial, Nat.choose]

#print axioms target_bound

end SharpBounds
