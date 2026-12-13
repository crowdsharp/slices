import HappyEndingDag.Specs

open scoped Classical

namespace HappyEndingDag.PentagonFivePlusHappyEndingGate


theorem pentagon_five_plus_happy_ending_gate_ok : HappyEndingDag.Specs.PentagonFivePlusHappyEndingGateSpec := by
  intro _ h₃ h₄ htail m pts hm hpts
  change ∃ g : Fin m → Fin (2 ^ (m - 2) + 1), Function.Injective g ∧
    ∀ a b c : Fin m, a < b → b < c → 0 < Specs.cross2D (pts (g a)) (pts (g b)) (pts (g c))
  by_cases h : m = 3
  · subst m
    exact h₃ pts hpts
  by_cases h₄' : m = 4
  · subst m
    exact h₄ pts hpts
  exact htail m pts (by omega) hpts

end HappyEndingDag.PentagonFivePlusHappyEndingGate
