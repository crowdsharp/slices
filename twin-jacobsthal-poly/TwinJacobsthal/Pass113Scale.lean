import TwinJacobsthal.Pass113Remainder

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass113
open Goldbach.ArithmeticSupports Pass110
noncomputable section

/-- An explicit exponential margin, proved from eight Taylor terms. -/
theorem million_log_four_le_sqrt {z : ℝ} (hz : Real.exp 6000 ≤ z) :
    1000000*(Real.log z)^4 ≤ z^(1/2:ℝ) := by
  have z0 : 0 < z := (Real.exp_pos _).trans_le hz
  let l := Real.log z
  have hl : 6000 ≤ l := (Real.le_log_iff_exp_le z0).mpr hz
  have hl0 : 0 ≤ l := by linarith
  have he := Real.sum_le_exp_of_nonneg (x:=l/2) (by positivity) 9
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6000) hl 4
  have h8 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ l^4 by positivity)
  have h1 : 0 ≤ l/2 := by positivity
  have h2 : 0 ≤ (l/2)^2 := by positivity
  have h3 : 0 ≤ (l/2)^3 := by positivity
  have h4' : 0 ≤ (l/2)^4 := by positivity
  have h5 : 0 ≤ (l/2)^5 := by positivity
  have h6 : 0 ≤ (l/2)^6 := by positivity
  have h7 : 0 ≤ (l/2)^7 := by positivity
  have hmargin : 1000000*l^4 ≤ Real.exp (l/2) := by
    linarith only [he,h8,h1,h2,h3,h4',h5,h6,h7]
  have heq : Real.exp (l/2) = z^(1/2:ℝ) := by
    rw [Real.rpow_def_of_pos z0]
    dsimp [l]
    congr 1
    ring
  rw [heq] at hmargin
  exact hmargin

/-- At exponent 47/2 and above, the finite remainder costs at most one
millionth of the density-scaled interval length. -/
theorem high_remainder_relative {z s : ℝ} (hz : Real.exp 6000 ≤ z)
    (hs : 47/2 ≤ s) (L : ℕ) (hL : z^s ≤ (L:ℝ)) :
    (upperRemainder (roughPrimes ⌈z⌉₊) (z^11+1):ℝ) ≤
      (L:ℝ)*sieveV z/1000000 := by
  have hz19 : 19 ≤ z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have z0 : 0 < z := by linarith
  have hr := normalized_top_remainder hz19
  have hm := mul_le_mul_of_nonneg_left (million_log_four_le_sqrt hz)
    (show 0 ≤ z^23 by positivity)
  have he : z^23*z^(1/2:ℝ) = z^(47/2:ℝ) := by
    rw [←Real.rpow_natCast z 23,←Real.rpow_add z0]
    norm_num
  rw [he] at hm
  have hp := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ z by linarith) hs
  have hnorm : (upperRemainder (roughPrimes ⌈z⌉₊) (z^11+1):ℝ)/sieveV z ≤
      (L:ℝ)/1000000 := by
    linarith only [hr,hm,hp,hL]
  have h := (div_le_iff₀ (sieveV_pos z)).mp hnorm
  nlinarith only [h]

/-- The normalized top-row remainder also has the manuscript-shaped
extra factor z^(-2) from exponent 51/2 onwards. -/
theorem high_remainder_absolute {z s : ℝ} (hz : Real.exp 6000 ≤ z)
    (hs : 51/2 ≤ s) :
    (upperRemainder (roughPrimes ⌈z⌉₊) (z^11+1):ℝ) ≤
      (1/z^2)*z^s/(Real.log z)^2 := by
  have hz19 : 19 ≤ z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have z0 : 0 < z := by linarith
  have l0 := Real.log_pos (show 1 < z by linarith)
  have hm := mul_le_mul_of_nonneg_left (million_log_four_le_sqrt hz)
    (show 0 ≤ z^25 by positivity)
  have he : z^25*z^(1/2:ℝ) = z^(51/2:ℝ) := by
    rw [←Real.rpow_natCast z 25,←Real.rpow_add z0]
    norm_num
  rw [he] at hm
  have hp := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ z by linarith) hs
  apply (top_remainder_power hz19).trans
  apply (le_div_iff₀ (sq_pos_of_pos l0)).mpr
  rw [one_div,inv_mul_eq_div]
  apply (le_div_iff₀ (sq_pos_of_pos z0)).mpr
  have hn : 0 ≤ z^25*(Real.log z)^4 := by positivity
  nlinarith only [hm,hp,hn]

end
end TwinJacobsthal.Pass113
