import RudinSquaresApDag.Specs
import Mathlib.Tactic.NormNum

namespace RudinSquaresApDag.StepTwoPlusBeyondNineRudinGate

open Specs

theorem step_two_plus_rudin_gate_ok : RudinSquaresApDag.Specs.StepTwoPlusBeyondNineRudinGateSpec := by
  intro hfermat hunit hshort hlong
  obtain ⟨C, hC, hlarge⟩ := hlong
  refine ⟨C, lt_of_lt_of_le (by norm_num) hC, ?_⟩
  intro N a q hN hq
  change (apSquareCount N a q : ℝ) ≤ C * Real.sqrt (N : ℝ)
  have hscale := mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg (N : ℝ))
  by_cases heq : q = 1
  · subst q
    exact (hunit N a hN).trans hscale
  by_cases h₉ : N ≤ 9
  · exact (hshort hfermat N a q hN h₉ hq).trans hscale
  exact hlarge N a q (by omega) (by omega)

#print axioms step_two_plus_rudin_gate_ok

end RudinSquaresApDag.StepTwoPlusBeyondNineRudinGate
