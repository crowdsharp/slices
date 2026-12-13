import GaussCircleDag.Specs
import Mathlib.Tactic.Linarith

namespace GaussCircleDag.SubLinearGaussCircleTailGate

open Specs

theorem sub_linear_gauss_circle_gate_ok : SubLinearGaussCircleTailGateSpec := by
  intro _ hbig hsmall htail ε hε
  by_cases he : (1 / 2 : ℝ) ≤ ε
  · obtain ⟨C, hC, hb⟩ := hbig
    exact ⟨C, by linarith, fun R hR => hb ε he R hR⟩
  · obtain ⟨C, hC, ht⟩ := htail ε hε (lt_of_not_ge he)
    refine ⟨C, by linarith, ?_⟩
    intro R hR
    by_cases hR' : R ≤ 30
    · have hreal : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      have hp := Real.rpow_le_rpow_of_exponent_le hreal
        (show (1 / 2 : ℝ) ≤ 1/2 + ε by linarith)
      exact (hsmall R hR hR').trans
        ((mul_le_mul_of_nonneg_left hp (by norm_num)).trans
          (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by linarith) _)))
    · exact ht R (lt_of_not_ge hR')

#print axioms sub_linear_gauss_circle_gate_ok

end GaussCircleDag.SubLinearGaussCircleTailGate
