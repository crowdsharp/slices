/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ro/b36-roelcke-modular-cusp-eigenvalue-floor/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Roelcke Modular-Surface Fundamental Rayleigh Constant 3π² ≥ C for SL₂(ℤ) \ ℍ (`C <= (2 * pi)^2 * (sqrt(3) / 2)^2 = 3 * pi^2  (29.608813...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ y : ℝ, Real.sqrt 3 / 2 ≤ y → C ≤ (2 * Real.pi * y) ^ 2

theorem target_bound : target_pred (296088132/10000000) := by
  intro y hy
  have h₁ : (296088132/10000000 : ℝ) ≤ 3*(3.14159265358979323846 : ℝ)^2 := by norm_num
  have h₂ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.14159265358979323846)
    Real.pi_gt_d20.le 2
  have hπ := Real.pi_pos
  have h₃ : (0 : ℝ) ≤ Real.pi * Real.sqrt 3 := by positivity
  have h₄ : Real.pi * Real.sqrt 3 ≤ 2 * Real.pi * y := by
    nlinarith only [mul_le_mul_of_nonneg_left hy (show (0 : ℝ) ≤ 2*Real.pi by positivity)]
  have h₅ := pow_le_pow_left₀ h₃ h₄ 2
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)] at h₅
  linarith only [h₁,h₂,h₅]

#print axioms target_bound

end SharpBounds
