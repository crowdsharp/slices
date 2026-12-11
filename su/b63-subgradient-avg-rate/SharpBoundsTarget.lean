/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/su/b63-subgradient-avg-rate/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Optimal subgradient step balancing at `η = R / (G * √T)`: `R^2/(2*η*T) + η*G^2/2 ≤ C * R * G / √T` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (R G : ℝ) (T : ℕ), 0 < R → 0 < G → 1 ≤ T →
    let η := R / (G * Real.sqrt (T : ℝ))
    R ^ 2 / (2 * η * (T : ℝ)) + η * G ^ 2 / 2 ≤ C * (R * G / Real.sqrt (T : ℝ))

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro R G T hR hG hT
  dsimp only
  rw [one_mul]
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hs := Real.sqrt_pos.2 hTpos
  have heq : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hTpos.le
  apply le_of_eq
  generalize Real.sqrt (T : ℝ) = s at *
  rw [← heq]
  field_simp [hR.ne', hG.ne', hs.ne']
  ring

#print axioms target_bound

end SharpBounds
