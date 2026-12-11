/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sa/b32-sato-tate-odd-3rd-moment-zero/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Vanishing 3rd Sato–Tate semicircle moment: `|(2 / π) ∫_0^π (2 cos θ)³ sin² θ dθ| ≤ C` (`C = 0` exact). -/
def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧ |(2 / Real.pi) * (∫ θ in Set.Icc (0 : ℝ) Real.pi, (2 * Real.cos θ) ^ 3 * (Real.sin θ) ^ 2)| ≤ C

theorem target_bound : target_pred 0 := by
  refine ⟨le_rfl, ?_⟩
  have hfun : (fun x : ℝ => (2 * Real.cos x) ^ 3 * Real.sin x ^ 2) =
      fun x => (8 : ℝ) * (Real.sin x ^ 2 * Real.cos x ^ (2 * 1 + 1)) := by
    funext x
    ring
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  change |(2 / Real.pi) * (∫ x in (0 : ℝ)..Real.pi, (2 * Real.cos x) ^ 3 * Real.sin x ^ 2)| ≤ 0
  rw [hfun, intervalIntegral.integral_const_mul, integral_sin_pow_mul_cos_pow_odd 2 1]
  simp [Real.sin_pi]

#print axioms target_bound

end SharpBounds
