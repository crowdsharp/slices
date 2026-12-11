/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/be/b406-beta4-alt-n18/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Dirichlet Beta β(4) Partial Sums (n = 18) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range 18, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 4))

theorem target_bound : target_pred (410093998847507436288650156262737779780123654070096 / 414678578925426209987945360676724578005750281640625) := by
  norm_num [target_pred, Finset.sum_range_succ]

#print axioms target_bound

end SharpBounds
