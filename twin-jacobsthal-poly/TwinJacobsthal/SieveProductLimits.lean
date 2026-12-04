import TwinJacobsthal.MertensElementaryBound

open Filter Topology
namespace TwinJacobsthal
noncomputable section

theorem sieveV_normalized_eq_twin_partial {z : ℝ} (hz : 3 < z) :
    sieveV z / (12 * (mertensProduct z)^2) = twinPrimePartialProduct ⌈z⌉₊ := by
  rw [sieveV_factorization hz]
  have hm : mertensProduct z ≠ 0 := (mertensPartialProduct_pos _).ne'
  field_simp [hm]
  ring

/-- A proved O(1/z) error for the factor left after the Mertens product is removed. -/
theorem sieveV_normalized_error {z : ℝ} (hz : 3 < z) :
    0 ≤ sieveV z / (12 * (mertensProduct z)^2) - twinPrimeConstant ∧
      sieveV z / (12 * (mertensProduct z)^2) - twinPrimeConstant ≤ 1 / (z - 1) := by
  rw [sieveV_normalized_eq_twin_partial hz]
  have hN : 3 ≤ ⌈z⌉₊ := by have : (3 : ℕ) < ⌈z⌉₊ := Nat.lt_ceil.mpr hz; omega
  have he := twinPrimeConstant_partial_error hN
  refine ⟨he.1, he.2.trans ?_⟩
  have hz0 : 0 < z - 1 := by linarith
  have hNz := Nat.le_ceil z
  have hN0 : 0 < (⌈z⌉₊ : ℝ) - 1 := by linarith
  exact (div_le_div_of_nonneg_right (twinPrimePartialProduct_le_one _) hN0.le).trans
    (one_div_le_one_div_of_le hz0 (by linarith))

theorem sieveV_normalized_tendsto :
    Tendsto (fun z : ℝ => sieveV z / (12 * (mertensProduct z)^2)) atTop
      (𝓝 twinPrimeConstant) := by
  apply (twinPrimePartialProduct_tendsto.comp tendsto_nat_ceil_atTop).congr'
  filter_upwards [eventually_gt_atTop (3 : ℝ)] with z hz
  exact (sieveV_normalized_eq_twin_partial hz).symm

/-- The two-dimensional normalized limit reduces precisely to the remaining
one-dimensional Mertens limit. -/
theorem sieveV_log_sq_tendsto_of_mertens {L : ℝ}
    (hM : Tendsto (fun z : ℝ => mertensProduct z * Real.log z) atTop (𝓝 L)) :
    Tendsto (fun z : ℝ => sieveV z * (Real.log z)^2) atTop
      (𝓝 (12 * twinPrimeConstant * L^2)) := by
  have ht := twinPrimePartialProduct_tendsto.comp tendsto_nat_ceil_atTop (α := ℝ)
  apply ((tendsto_const_nhds.mul ht).mul (hM.pow 2)).congr'
  filter_upwards [eventually_gt_atTop (3 : ℝ)] with z hz
  rw [sieveV_factorization hz]
  simp only [Function.comp_apply]
  ring

theorem sieveV_leading_log_sq_tendsto_of_mertens {L : ℝ}
    (hM : Tendsto (fun z : ℝ => mertensProduct z * Real.log z) atTop (𝓝 L)) :
    Tendsto (fun z : ℝ => sieveV z * gContourLeadingCoefficient * (Real.log z)^2) atTop
      (𝓝 (L^2 / 2)) := by
  have hh := (sieveV_log_sq_tendsto_of_mertens hM).mul_const gContourLeadingCoefficient
  have he : (12 * twinPrimeConstant * L^2) * gContourLeadingCoefficient = L^2 / 2 := by
    rw [gContourLeadingCoefficient_twinPrimeConstant]
    field_simp [twinPrimeConstant_pos.ne']
    ring
  rw [he] at hh
  convert hh using 1
  funext z
  ring

/-- Transfer of any two-sided Mertens enclosure, with the twin constant and
a finite upper factor kept explicit. -/
theorem sieveV_log_sq_enclosure {z L U : ℝ} (hz : 3 < z) (hL : 0 ≤ L)
    (hlo : L ≤ mertensProduct z * Real.log z)
    (hhi : mertensProduct z * Real.log z ≤ U)
    (N : ℕ) (hN : N ≤ ⌈z⌉₊) :
    12 * twinPrimeConstant * L^2 ≤ sieveV z * (Real.log z)^2 ∧
      sieveV z * (Real.log z)^2 ≤ 12 * twinPrimePartialProduct N * U^2 := by
  have hm0 : 0 ≤ mertensProduct z * Real.log z := hL.trans hlo
  have hU : 0 ≤ U := hm0.trans hhi
  have hl2 : L^2 ≤ (mertensProduct z)^2 * (Real.log z)^2 := by nlinarith
  have hu2 : (mertensProduct z)^2 * (Real.log z)^2 ≤ U^2 := by nlinarith
  have hl := mul_le_mul_of_nonneg_right (sieveV_twin_constant_lower hz) (sq_nonneg (Real.log z))
  have hu := mul_le_mul_of_nonneg_right (sieveV_partial_upper hz N hN) (sq_nonneg (Real.log z))
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hl2
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) twinPrimeConstant_pos.le)]
  · nlinarith [mul_le_mul_of_nonneg_left hu2
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) (twinPrimePartialProduct_pos N).le)]

end
end TwinJacobsthal
