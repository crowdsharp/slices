/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pa/b76-packing-density-8d-viazovska/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Optimal 8D `E₈` sphere packing density `π^4 / 384 ≥ C` (`≈ 0.25366951`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let d : ℝ := Real.pi ^ 4 / 384
  (∑ j ∈ Finset.range 27, (1 : ℕ)) = 27 ∧
  (C ≤ d)

theorem target_bound : target_pred (0.25366950790104801363) := by
  refine ⟨by simp, ?_⟩
  apply (le_div_iff₀ (show (0:ℝ) < 384 by norm_num)).2
  exact (by norm_num : (0.25366950790104801363:ℝ)*384 ≤ (3.14159265358979323846:ℝ)^4).trans
    (pow_le_pow_left₀ (by norm_num) Real.pi_gt_d20.le 4)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
