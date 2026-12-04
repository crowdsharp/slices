import TwinJacobsthal.Pass104Cubic
import TwinJacobsthal.Pass104Moment
namespace TwinJacobsthal.Pass104
open Pass103 Goldbach.ArithmeticSupports
noncomputable section

theorem signed_cubic_lower {q : ℕ} (hq : Real.exp 6000≤(q:ℝ)) {X : ℝ} (hx : 1≤X) (hu : X≤3) :
    coefficient*(X^2-momentShape X)-3/1000 ≤ Pass101.signedFour q ((q:ℝ)^X) := by
  let L := Real.log q
  let W := (q:ℝ)^X
  let V := weightedJWindow q W (fun t => (Real.log W-Real.log t)^2)
  have hq1 : (1:ℝ)<q := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hL : 0<L := Real.log_pos hq1
  have hC : 0≤coefficient := (div_pos (Real.exp_pos _) (by norm_num)).le
  have hC' : coefficient≤158/1000 := by
    unfold coefficient
    linarith only [initial_coefficient.2]
  have h1 := first_moment_error_general hq hx
  have hx2 : ((X-1)*Real.log q)^2 ≤ (2*Real.log q)^2 := by
    apply pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hx) hL.le) (mul_le_mul_of_nonneg_right (by linarith) hL.le)
  have h := h1.trans (mul_le_mul_of_nonneg_left hx2 (by norm_num))
  change |V-L^2*momentShape X|≤(557/1000000)*(2*L)^2 at h
  have hn : |V/L^2-momentShape X| ≤ 4*(557/1000000) := by
    rw [show V/L^2-momentShape X=(V-L^2*momentShape X)/L^2 by field_simp <;> ring,abs_div,abs_of_nonneg (sq_nonneg L)]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [h]
  have hcn := mul_le_mul_of_nonneg_left (abs_le.mp hn).1 hC
  have hcp := mul_le_mul_of_nonneg_left (abs_le.mp hn).2 hC
  have hraw := finite_cubic_lower hq hx hu
  dsimp only at hraw
  have he : weightedJWindow q W (fun t => coefficient*((Real.log W-Real.log t)/L)^2) =
      coefficient*(V/L^2) := by
    unfold weightedJWindow V
    unfold weightedJWindow
    rw [Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  change coefficient*X^2-weightedJWindow q W _-(_+_*_) ≤ Pass101.signedFour q W at hraw
  rw [he] at hraw
  have hcut : (q:ℝ)≤W := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hq1.le hx
  have hm := (abs_le.mp (mass_error hq hcut)).2
  rw [jWindowModel,Real.log_rpow (by linarith : 0<(q:ℝ)),Real.log_mul (by linarith) (Real.log_pos hq1).ne'] at hm
  have h3 := Real.log_le_log (by linarith : 0<X) hu
  change coefficient*(X^2-momentShape X)-3/1000 ≤ Pass101.signedFour q W
  linarith only [hraw,hm,h3,log_three_enclosure_pass34.2,hC',hcp]

theorem signed_three {q : ℕ} (hq : Real.exp 6000≤(q:ℝ)) :
    (8205/10000:ℝ)≤Pass101.signedFour q ((q:ℝ)^3) := by
  have h := signed_cubic_lower hq (X:=3) (by norm_num) (by norm_num)
  rw [show ((q:ℝ)^(3:ℝ))=((q:ℝ)^3) by exact Real.rpow_natCast ..] at h
  have hm : (52249/10000:ℝ) ≤ (3:ℝ)^2-momentShape 3 := by
    unfold momentShape; linarith only [log_three_enclosure_pass34.2]
  have hh := mul_le_mul initial_coefficient.1 hm (by norm_num) (by positivity)
  change _ ≤ coefficient*(_-_) at hh
  linarith only [hh,h]

end
end TwinJacobsthal.Pass104
