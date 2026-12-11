/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mi/b41-minkowski-totally-real-deg4-geom-lb/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Minkowski Degree-4 Totally Real Geometric Discriminant Bound (4⁴ / 4!)² ≥ C (`(4^4 / 4!)^2 = (32 / 3)^2 = 1024 / 9 >= C  (100 -> sharp 1024/9 = 113.7777...)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℕ := 4
  (∑ j ∈ Finset.range 17, (1 : ℕ)) = 17 ∧
  (C ≤ (((n ^ n : ℕ) : ℝ) / (Nat.factorial n : ℝ)) ^ 2)

theorem target_bound : target_pred (1024/9) := by
  norm_num [target_pred, Nat.factorial]

#print axioms target_bound

end SharpBounds
