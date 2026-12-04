import BrunTitchmarsh.LogSeriesBounds

/-! The reciprocal improvement needed on bounded analytic windows. -/
namespace BrunTitchmarsh

theorem optimized_shift_identity {t : ℝ} (ht : t + 1 ≠ 0) :
    t^2 / (t + 1) = t - 1 + 1 / (t + 1) := by
  field_simp
  ring

theorem optimized_denominator_with_bonus {P y L D : ℝ} (hy : 0 ≤ y)
    (hL : 0 < L) (hD : 0 < D)
    (hLD : D ≤ 2 * L - 1 + 1 / (2 * L + 1))
    (hP : P ≤ y / L + y / (2 * L^2)) : P ≤ 2 * y / D := by
  have ht : 0 < 2 * L + 1 := by linarith
  have hprod : (2 * L + 1) * D ≤ 4 * L^2 := by
    rw [← optimized_shift_identity (ne_of_gt ht)] at hLD
    have h := (le_div_iff₀ ht).mp hLD
    nlinarith
  apply hP.trans
  apply (le_div_iff₀ hD).mpr
  have hid : (y / L + y / (2 * L^2)) * D = y * ((2 * L + 1) * D) / (2 * L^2) := by
    field_simp
    ring
  rw [hid]
  apply (div_le_iff₀ (by positivity : 0 < 2 * L^2)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hprod hy]

end BrunTitchmarsh
