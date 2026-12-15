import WeakHallGapDag.Specs

open scoped Classical

namespace WeakHallGapDag.SubHalfAsymptoticHallGapGate


theorem subhalf_asymptotic_hall_gate_ok : WeakHallGapDag.Specs.SubHalfAsymptoticHallGapGateSpec := by
  intro large finiteCase tail ε hε
  by_cases hlarge : (1 / 2 : ℝ) ≤ ε
  · exact large ε hlarge
  obtain ⟨X, c₁, hX, hc₁, htail⟩ := tail ε hε (lt_of_not_ge hlarge)
  obtain ⟨c₀, hc₀, hfinite⟩ := finiteCase X ε hX hε (lt_of_not_ge hlarge)
  refine ⟨min c₀ c₁, lt_min hc₀ hc₁, ?_⟩
  intro x y hx hneq
  have hnonneg : 0 ≤ ((x : ℝ) ^ ((1 / 2 : ℝ) - ε)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases h : x ≤ X
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hnonneg).trans (hfinite x y hx h hneq)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hnonneg).trans (htail x y (lt_of_not_ge h) hneq)

end WeakHallGapDag.SubHalfAsymptoticHallGapGate
