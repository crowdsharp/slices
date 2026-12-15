import ElliottHalberstamDag.Specs

namespace ElliottHalberstamDag.BeyondSquareRootElliottHalberstamGate

theorem beyond_sqrt_eh_gate_ok : Specs.BeyondSquareRootElliottHalberstamGateSpec := by
  intro _ bv mono hard ε A hε hε₁ hA
  by_cases hhalf : (1/2:ℝ) < ε
  · exact bv ε A hhalf hε₁ hA
  exact mono ε A (max A 1) hε hε₁ (hA) (le_max_left _ _)
    (hard ε (max A 1) hε (le_of_not_gt hhalf) (le_max_right _ _))

#print axioms beyond_sqrt_eh_gate_ok
end ElliottHalberstamDag.BeyondSquareRootElliottHalberstamGate
