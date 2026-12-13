import BrualdiRainbowTreesDag.Specs

open scoped Classical

namespace BrualdiRainbowTreesDag.FourPlusPairsBrualdiRainbowGate


theorem m4_plus_brualdi_gate_ok : BrualdiRainbowTreesDag.Specs.FourPlusPairsBrualdiRainbowGateSpec := by
  intro _ small _ large m col hm hsym hcolor
  by_cases h : m = 3
  · subst m
    exact small col hsym hcolor
  · exact large m col (by omega) hsym hcolor

end BrualdiRainbowTreesDag.FourPlusPairsBrualdiRainbowGate
