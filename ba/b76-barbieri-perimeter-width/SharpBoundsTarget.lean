/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ba/b76-barbieri-perimeter-width/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Pi.Bounds

namespace SharpBounds

/-- Barbier's theorem perimeter-to-width ratio `π * w / w = π ≥ C`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ w : ℝ, 0 < w → C ≤ (Real.pi * w) / w

theorem target_bound : target_pred (314159265358979323846 / 100000000000000000000 : ℝ) := by
  intro w hw
  rw [mul_div_cancel_right₀ _ hw.ne']
  linarith only [Real.pi_gt_d20]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
