import ManinCubicSurfaceDag.Specs

open scoped Classical

namespace ManinCubicSurfaceDag.SubCubicManinFermatSurfaceGate


theorem subcubic_manin_gate_ok : ManinCubicSurfaceDag.Specs.SubCubicManinFermatSurfaceGateSpec := by
  intro hbox hlarge hsmall hsub ε hε
  change ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 2 ≤ B →
    (ManinCubicSurfaceDag.Specs.fermatCubicNonLinePts B : ℝ) ≤  C * (B : ℝ) ^ (1 + ε)
  by_cases he : 2 ≤ ε
  · exact ⟨27, by norm_num, hlarge hbox ε he⟩
  · obtain ⟨C, hC, htail⟩ := hsub ε hε (lt_of_not_ge he)
    have hC0 : (0 : ℝ) < C := lt_of_lt_of_le (by norm_num) hC
    refine ⟨C, hC0, ?_⟩
    intro B hB
    by_cases h5 : B ≤ 5
    · rw [hsmall B hB h5, Nat.cast_zero]
      exact mul_nonneg hC0.le (Real.rpow_nonneg (Nat.cast_nonneg B) _)
    · exact htail B (by omega)

end ManinCubicSurfaceDag.SubCubicManinFermatSurfaceGate
