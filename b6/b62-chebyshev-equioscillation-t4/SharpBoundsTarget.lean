/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/b62-chebyshev-equioscillation-t4/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Monic Chebyshev quartic minimax bound on `[-1, 1]`: `|x^4 - x^2 + 1/8| ≤ C` (`C = 1/8`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, -1 ≤ x → x ≤ 1 → |x ^ 4 - x ^ 2 + (1 : ℝ) / 8| ≤ C

theorem target_bound : target_pred (1 / 8) := by
  intro x hxlo hxhi
  have hx : 0 ≤ 1 - x ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1 - x by linarith) (show 0 ≤ x + 1 by linarith)]
  refine abs_le.mpr ⟨?_, ?_⟩
  · nlinarith only [sq_nonneg (x ^ 2 - 1 / 2)]
  · nlinarith only [mul_nonneg (sq_nonneg x) hx]

#print axioms target_bound

end SharpBounds
