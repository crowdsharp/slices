/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pa/b76-packing-density-2d-thue/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Optimal 2D hexagonal disk packing density `π / (2 * √3) ≥ C` (`≈ 0.90689968`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let d : ℝ := Real.pi / (2 * Real.sqrt 3)
  (∑ j ∈ Finset.range 24, (1 : ℕ)) = 24 ∧
  (C ≤ d)

theorem target_bound : target_pred (0.90689968211710892529) := by
  refine ⟨by simp, ?_⟩
  have hs : Real.sqrt 3 ≤ 1.73205080756887729352744634152 :=
    (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  apply (le_div_iff₀ (show 0 < (2 : ℝ)*Real.sqrt 3 by positivity)).2
  calc
    _ ≤ (0.90689968211710892529 : ℝ)*(2*1.73205080756887729352744634152) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by norm_num)) (by norm_num)
    _ ≤ (3.14159265358979323846 : ℝ) := by norm_num
    _ ≤ Real.pi := Real.pi_gt_d20.le

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
