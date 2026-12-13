import MahlerZNumbersDag.Specs

namespace MahlerZNumbersDag.AtLeastOneLowFractMahlerGate

open Specs

theorem x_ge1_low_fract_mahler_gate_ok : AtLeastOneLowFractMahlerGateSpec := by
  intro hzero hunit htail x hx
  by_cases h : x < 1
  · exact hunit x hx h
  by_cases hf : (1 / 2 : ℝ) ≤ Int.fract x
  · exact hzero x hf
  exact htail x (le_of_not_gt h) (lt_of_not_ge hf)

#print axioms x_ge1_low_fract_mahler_gate_ok

end MahlerZNumbersDag.AtLeastOneLowFractMahlerGate
