/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ga/b85-gauss-bonnet-sphere-4pi/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Gauss–Bonnet total curvature of `S²`: `2 * Real.pi * 2 = 4 * Real.pi ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let chi : ℝ := 2
  (∑ j ∈ Finset.range 11, (1 : ℕ)) = 11 ∧
  (C ≤ 2 * Real.pi * chi)

theorem target_bound : target_pred (157079632679489661923 / 12500000000000000000 : ℝ) := by
  refine ⟨by simp, ?_⟩
  linarith only [Real.pi_gt_d20]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
