/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pa/b76-packing-density-4d-d4/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- 4D `D₄` lattice sphere packing density `π^2 / 16 ≥ C` (`≈ 0.61685028`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let d : ℝ := Real.pi ^ 2 / 16
  (∑ j ∈ Finset.range 26, (1 : ℕ)) = 26 ∧
  (C ≤ d)

theorem target_bound : target_pred (0.61685027506808491367) := by
  refine ⟨by simp, ?_⟩
  apply (le_div_iff₀ (show (0:ℝ) < 16 by norm_num)).2
  exact (by norm_num : (0.61685027506808491367:ℝ)*16 ≤ (3.14159265358979323846:ℝ)^2).trans
    (pow_le_pow_left₀ (by norm_num) Real.pi_gt_d20.le 2)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
