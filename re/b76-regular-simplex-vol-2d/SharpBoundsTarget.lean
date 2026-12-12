/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under re/b76-regular-simplex-vol-2d/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Area of unit-edge equilateral triangle `Real.sqrt 3 / 4 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let a : ℝ := 1
  (∑ j ∈ Finset.range 15, (1 : ℕ)) = 15 ∧
  (C ≤ (Real.sqrt 3 / 4) * a ^ 2)

theorem target_bound : target_pred (433012701892219323 / 1000000000000000000 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  simp only [one_pow, mul_one]
  change (433012701892219323 / 1000000000000000000 : ℝ) ≤ Real.sqrt 3 / 4
  have h : (4 * (433012701892219323 / 1000000000000000000) : ℝ) ≤ Real.sqrt 3 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
