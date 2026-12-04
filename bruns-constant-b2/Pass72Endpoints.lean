import Pass70Prefix

namespace TwinBrunSieve.Certificate72

theorem finite_prefix_transfer {x y : ℝ} (hx : (660162096918415:ℝ)/10^15 ≤ x)
    (hl : x-y ≤ (3/4:ℝ)*(401743441/10^15)) : (660161795610834:ℝ)/10^15 ≤ y := by
  linarith only [hx,hl]

theorem constant_lower_of_prefix {C x : ℝ}
    (h : x*(1-1/(1800005:ℝ)) ≤ C/2)
    (hx : (660161795610834:ℝ)/10^15 ≤ x) : (132032285770:ℝ)/10^11 ≤ C := by
  linarith only [h,hx]

theorem reciprocal_upper {C : ℝ} (hp : 0 < C) (h : (132032285770:ℝ)/10^11 ≤ C) :
    1/(12*C) ≤ (6311587568:ℝ)/10^11 := by
  apply (div_le_iff₀ (mul_pos (by norm_num) hp)).mpr
  linarith only [h]

theorem reciprocal_lower {C : ℝ} (hp : 0 < C) (h : C ≤ (132032419387:ℝ)/10^11) :
    (6311581179:ℝ)/10^11 ≤ 1/(12*C) := by
  apply (le_div_iff₀ (mul_pos (by norm_num) hp)).mpr
  linarith only [h]

end TwinBrunSieve.Certificate72


