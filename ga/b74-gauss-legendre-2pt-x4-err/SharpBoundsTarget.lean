/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ga/b74-gauss-legendre-2pt-x4-err/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- 2-point Gauss–Legendre error constant on `[-1, 1]` tested on `x^4 / 24`: `(2/5 - 2/9) / 24 = 1/135 ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let r : ℝ := 1 / Real.sqrt 3
  (∑ j ∈ Finset.range 4, (1 : ℕ)) = 4 ∧
  (((2 / 5 : ℝ) - (r ^ 4 + (-r) ^ 4)) / 24 ≤ C)

theorem target_bound : target_pred (1/135) := by
  let r : ℝ := 1 / Real.sqrt 3
  have hr : r ^ 2 = 1 / 3 := by
    rw [show r = 1 / Real.sqrt 3 from rfl, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  change (∑ _j ∈ Finset.range 4, (1 : ℕ)) = 4 ∧ (2 / 5 - (r ^ 4 + (-r)^4)) / 24 ≤ 1/135
  refine ⟨by decide, ?_⟩
  rw [show r^4 + (-r)^4 = 2 * (r^2)^2 by ring, hr]
  norm_num

#print axioms target_bound

end SharpBounds
