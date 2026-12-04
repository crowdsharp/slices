import TwinJacobsthal.QMassFiniteChecker

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

/-- The absolute G-kernel Euler factor, expressed using the three-quarter power t. -/
def gMassFactorAt (x t : ℝ) : ℝ :=
  1+4/((x-2)*t)+(3*x+2)/((x-2)*t^2)+(2*x)/((x-2)*t^3)

def gMassLocalFactor (x : ℝ) : ℝ := gMassFactorAt x (x^(3/4:ℝ))

theorem gMassFactorAt_pos {x t : ℝ} (hx : 5≤x) (ht : 0<t) : 0<gMassFactorAt x t := by
  unfold gMassFactorAt
  have hd : 0<x-2 := by linarith
  positivity

theorem gMassFactorAt_antitone {x s t : ℝ} (hx : 5≤x) (hs : 0<s) (hst : s≤t) :
    gMassFactorAt x t≤gMassFactorAt x s := by
  have hd : 0<x-2 := by linarith
  have h1 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤4)
    (mul_pos hd hs) (mul_le_mul_of_nonneg_left hst hd.le)
  have h2 := div_le_div_of_nonneg_left (show 0≤3*x+2 by linarith)
    (mul_pos hd (pow_pos hs 2)) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hst 2) hd.le)
  have h3 := div_le_div_of_nonneg_left (show 0≤2*x by linarith)
    (mul_pos hd (pow_pos hs 3)) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hst 3) hd.le)
  unfold gMassFactorAt
  linarith

theorem gMassFactorAt_le_q {x t : ℝ} (hx : 5≤x) (ht : 0<t) :
    gMassFactorAt x t≤qMassFactorAt x t := by
  have hd : 0<x-2 := by linarith
  have h1 := div_le_div_of_nonneg_right (show (4:ℝ)≤6 by norm_num) (by positivity : 0≤(x-2)*t)
  have h2 := div_le_div_of_nonneg_right (show 3*x+2≤3*x+6 by linarith) (by positivity : 0≤(x-2)*t^2)
  have h3 := div_le_div_of_nonneg_right (show 2*x≤2*x+2 by linarith) (by positivity : 0≤(x-2)*t^3)
  unfold gMassFactorAt qMassFactorAt
  linarith

theorem gMassLocalFactor_large {x : ℝ} (hx : 256≤x) :
    gMassLocalFactor x≤1+5*x^(-(3/2:ℝ)) :=
  (gMassFactorAt_le_q (by linarith) (Real.rpow_pos_of_pos (by linarith) _)).trans
    (qMassLocalFactor_large hx)

theorem gWeightedKernel_prime_power_sum {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, kernelAbsWeight gContourCorrection (1/4) (p^k))=
      if 5≤p then gMassLocalFactor (p:ℝ) else 1 := by
  rw [(cubic_prime_power_hasSum _ p (kernelAbsWeight_one _ _ gContourCorrection_one)
    (fun k => kernelAbsWeight_prime_power_zero _ _ _ _ (gContourCorrection_prime_pow_ge_four hp k))).tsum_eq]
  by_cases h5 : 5≤p
  · have hpr : (5:ℝ)≤p := by exact_mod_cast h5
    have hp0 : (0:ℝ)<p := by linarith
    have hd : 0<(p:ℝ)-2 := by linarith
    rw [if_pos h5]
    simp only [kernelAbsWeight,gContourCorrection_prime hp h5,
      gContourCorrection_prime_square hp h5,gContourCorrection_prime_cube hp h5,
      Nat.cast_pow,neg_div,abs_neg,abs_of_nonneg (show 0≤4/((p:ℝ)*((p:ℝ)-2)) by positivity),
      abs_of_nonneg (show 0≤(3*(p:ℝ)+2)/((p:ℝ)^2*((p:ℝ)-2)) by positivity),
      abs_of_nonneg (show 0≤2/((p:ℝ)^2*((p:ℝ)-2)) by positivity)]
    rw [← Real.rpow_pow_comm hp0.le (1/4) 2,← Real.rpow_pow_comm hp0.le (1/4) 3]
    have he : (p:ℝ)^(1/4:ℝ)=(p:ℝ)/(p:ℝ)^(3/4:ℝ) := by
      calc
        _ = (p:ℝ)^(1-(3/4):ℝ) := by norm_num
        _ = _ := by rw [Real.rpow_sub hp0,Real.rpow_one]
    rw [he]
    unfold gMassLocalFactor gMassFactorAt
    field_simp
    ring
  · rw [if_neg h5]
    have hs := prime_lt_five_cases hp h5
    have h1 := gContourCorrection_small_prime_pow (k:=1) hs (by decide)
    simp only [pow_one] at h1
    simp [kernelAbsWeight,h1,gContourCorrection_small_prime_pow (k:=2) hs (by decide),
      gContourCorrection_small_prime_pow (k:=3) hs (by decide)]

end
end TwinJacobsthal
