/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under re/b76-reuleaux-triangle-area/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Pi.Bounds

namespace SharpBounds

/-- Area of unit-width Reuleaux triangle `(Real.pi - Real.sqrt 3) / 2 ≤ C` (`≈ 0.704771`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let w : ℝ := 1
  (∑ j ∈ Finset.range 13, (1 : ℕ)) = 13 ∧
  (((Real.pi - Real.sqrt 3) / 2) * w ^ 2 ≤ C)

theorem target_bound : target_pred (704770923010457973 / 1000000000000000000 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  simp only [one_pow, mul_one]
  change (Real.pi - Real.sqrt 3) / 2 ≤ (704770923010457973 / 1000000000000000000 : ℝ)
  have h : (1.73205080756887729352 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith only [h,Real.pi_lt_d20]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
