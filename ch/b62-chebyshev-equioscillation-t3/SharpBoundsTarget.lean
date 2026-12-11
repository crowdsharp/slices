/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/b62-chebyshev-equioscillation-t3/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Monic Chebyshev cubic minimax bound on `[-1, 1]`: `|x^3 - (3/4)*x| ≤ C` (`C = 1/4`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, -1 ≤ x → x ≤ 1 → |x ^ 3 - (3 : ℝ) / 4 * x| ≤ C

private theorem cubic_factor (x : ℝ) :
    (x ^ 3 - (3 : ℝ) / 4 * x) ^ 2 - (1 : ℝ) / 16 =
      (x ^ 2 - 1) * (x ^ 2 - (1 : ℝ) / 4) ^ 2 := by
  ring

theorem target_bound : target_pred (1 / 4) := by
  intro x hxlo hxhi
  have hx : x ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1 - x by linarith) (show 0 ≤ x + 1 by linarith)]
  have hprod := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
    (sq_nonneg (x ^ 2 - (1 : ℝ) / 4))
  apply abs_le_of_sq_le_sq _ (by norm_num)
  nlinarith only [cubic_factor x, hprod]

#print axioms target_bound

end SharpBounds
