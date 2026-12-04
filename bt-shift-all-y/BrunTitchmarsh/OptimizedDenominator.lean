import BrunTitchmarsh.LogSeriesBounds

/-! Exact algebra turning the optimized sieve envelope into a logarithmic denominator. -/
namespace BrunTitchmarsh

theorem optimized_denominator_bound {P y L D : ℝ} (hy : 0 ≤ y) (hD : 0 < D)
    (hLD : D + 1 ≤ 2 * L) (hP : P ≤ y / L + y / (2 * L^2)) :
    P ≤ 2 * y / D := by
  have hL : 0 < L := by linarith
  apply hP.trans
  apply (le_div_iff₀ hD).mpr
  have hid : (y / L + y / (2 * L^2)) * D = y * ((2 * L + 1) * D) / (2 * L^2) := by
    field_simp
    ring
  rw [hid]
  apply (div_le_iff₀ (by positivity : 0 < 2 * L^2)).mpr
  have hprod : (2 * L + 1) * D ≤ 4 * L^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 2 * L + 1 by linarith) (show 0 ≤ 2 * L - 1 - D by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hprod hy]

end BrunTitchmarsh
