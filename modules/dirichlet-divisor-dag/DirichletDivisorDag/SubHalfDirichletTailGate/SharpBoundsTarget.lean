import DirichletDivisorDag.Specs

open scoped Classical

namespace DirichletDivisorDag.SubHalfDirichletTailGate


theorem sub_half_dirichlet_gate_ok : DirichletDivisorDag.Specs.SubHalfDirichletTailGateSpec := by
  intro hIdentity hClassical hSmall hTail ε hε
  by_cases hQuarter : (1 / 4 : ℝ) ≤ ε
  · obtain ⟨C, hC, hBound⟩ := hClassical hIdentity
    exact ⟨C, hC, hBound ε hQuarter⟩
  · obtain ⟨C, hC, hBound⟩ := hTail ε hε (lt_of_not_ge hQuarter)
    refine ⟨C, by linarith, fun N hN => ?_⟩
    by_cases hCap : N ≤ 100
    · exact (hSmall N hN hCap).trans (by
        apply mul_le_mul (by linarith)
        · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith)
        · positivity
        · linarith)
    · exact hBound N (by omega)

end DirichletDivisorDag.SubHalfDirichletTailGate
