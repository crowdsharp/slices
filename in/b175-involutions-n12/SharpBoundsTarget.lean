/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/in/b175-involutions-n12/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Symmetric Group Involutions I_12 (n = 12). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (12 / 2 + 1), Nat.factorial 12 / (Nat.factorial (12 - 2 * k) * 2 ^ k * Nat.factorial k) : ℕ) : ℝ)

set_option maxRecDepth 2048 in
theorem target_bound : target_pred 140152 := by
  unfold target_pred
  norm_num [Finset.sum_range_succ, Nat.factorial]

#print axioms target_bound

end SharpBounds
