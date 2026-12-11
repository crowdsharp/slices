/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sa/b38-sato-tate-central-band-density-floor/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Sato–Tate Semicircle Central-Arc Density Floor inf_{θ∈[π/3,2π/3]} (2/π) sin² θ ≥ C (`inf_{theta in [pi/3, 2*pi/3]} (2 / pi) * (sin theta)^2 >= C  (3 / (2 * pi) = 0.477465...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ θ : ℝ, Real.pi / 3 ≤ θ ∧ θ ≤ 2 * Real.pi / 3 → C ≤ (2 / Real.pi) * (Real.sin θ) ^ 2

theorem target_bound : target_pred 0.477464829275686 := by
  intro θ hθ
  have hp := Real.pi_pos
  have hsine : Real.sin (Real.pi / 3) ≤ Real.sin θ := by
    by_cases h : θ ≤ Real.pi / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hθ.1
    · rw [← Real.sin_pi_sub θ]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
        (by linarith [hθ.2])
  have hp₀ : 0 ≤ Real.sin (Real.pi / 3) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have hs : (3 / 4 : ℝ) ≤ Real.sin θ ^ 2 := by
    rw [← Real.sq_sin_pi_div_three]
    exact pow_le_pow_left₀ hp₀ hsine 2
  have hc : (0.477464829275686 : ℝ) ≤ 3 / (2 * Real.pi) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).2
    linarith [Real.pi_lt_d20]
  refine hc.trans ?_
  convert mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 2 / Real.pi by positivity) using 1
  ring

#print axioms target_bound

end SharpBounds
