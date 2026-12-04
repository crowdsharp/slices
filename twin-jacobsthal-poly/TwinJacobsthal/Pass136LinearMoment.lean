import TwinJacobsthal.Pass136HighMoment
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace TwinJacobsthal.Pass136
open Goldbach.ArithmeticSupports Goldbach.LogDP Pass104 Set
noncomputable section
set_option maxHeartbeats 3500000

def halfWeight (q : ℕ) (Y : ℝ) (p : ℕ) : ℝ :=
  (Real.log ((q:ℝ)^Y)-Real.log p)/Real.log q

def halfMoment (q : ℕ) (Y : ℝ) : ℝ :=
  ∑ p ∈ primeJWindow q ((q:ℝ)^Y),jWeight p*halfWeight q Y p

theorem half_moment_high {q : ℕ} (hq : Real.exp 600000+1 ≤ (q:ℝ)) {Y : ℝ} (hY : 1 ≤ Y) :
    2*(Y*Real.log Y-Y+1)-(6/10^6)*(Y-1) ≤ halfMoment q Y := by
  let L := Real.log q
  let W := (q:ℝ)^Y
  have hq1 : 1 < (q:ℝ) := by linarith [Real.add_one_le_exp (600000:ℝ)]
  have hq0 : 0 < (q:ℝ) := by linarith
  have hL : 0 < L := Real.log_pos hq1
  have hcut : (q:ℝ) ≤ W := by
    simpa only [W,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hq1.le hY
  have h := weightedJWindow_error_of_discrepancy hq1 hcut
    (f:=fun t => Real.log W-Real.log t) (f':=fun t => -1/t)
    (fun t ht => by
      have ht0 : 0 < t := hq0.trans_le ht.1
      simpa only [neg_div,one_div] using (Real.hasDerivAt_log ht0.ne').const_sub (Real.log W))
    (continuousOn_const.div continuousOn_id (fun t ht => (hq0.trans_le ht.1).ne'))
    (sub_nonneg.mpr le_rfl)
    (fun t ht => div_nonpos_of_nonpos_of_nonneg (by norm_num) (hq0.trans_le ht.1).le)
    (fun t ht => mass_error_high hq ht.1)
  have hI := integral_logQuadraticKernel_rpow hq1 hY 0 1 0
  simp only [logQuadraticKernel,logQuadraticMoment,zero_mul,zero_add,mul_one,one_mul,add_zero] at hI
  change (∫ t in (q:ℝ)..W, (Real.log W-Real.log t)*(2/(t*Real.log t))) = _ at hI
  have hM : weightedJWindow q W (fun t => Real.log W-Real.log t) = halfMoment q Y*L := by
    unfold weightedJWindow halfMoment halfWeight
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    dsimp [W,L]
    field_simp [(Real.log_pos hq1).ne']
  rw [hI,hM,Real.log_rpow hq0] at h
  have hl := (abs_le.mp h).1
  apply le_of_mul_le_mul_right _ hL
  linarith only [hl]

theorem half_moment_rational_floor {q : ℕ} (hq : Real.exp 600000+1 ≤ (q:ℝ)) {Y : ℝ} (hY : 1 ≤ Y) :
    2*(Y-1)^2/(Y+1)-(6/10^6)*(Y-1) ≤ halfMoment q Y := by
  have h := Real.le_log_one_add_of_nonneg (sub_nonneg.mpr hY)
  rw [show 1+(Y-1)=Y by ring,show Y-1+2=Y+1 by ring] at h
  have hm := mul_le_mul_of_nonneg_left h (show 0≤Y by linarith)
  have he : 2*(Y*(2*(Y-1)/(Y+1))-Y+1)=2*(Y-1)^2/(Y+1) := by field_simp; ring
  have hl : 2*(Y-1)^2/(Y+1) ≤ 2*(Y*Real.log Y-Y+1) := by rw [← he]; linarith only [hm]
  exact (sub_le_sub_right hl _).trans (half_moment_high hq hY)

end
end TwinJacobsthal.Pass136
