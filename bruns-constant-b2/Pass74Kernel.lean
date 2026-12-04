import TwinBrunSieve.KernelPolynomialIntegrals
import TwinBrunSieve.KernelLogIntegrals
import TwinBrunSieve.RationalLogCertificates
import TwinBrunSieve.SieveScaleCore

/-! Kernel moments and scale at the fixed manuscript parameters. The
   alternating-polynomial estimates specialize the original Pass 62 proofs. -/
namespace TwinBrunSieve.Certificate74
open MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

private noncomputable def kernelPoly111 (m : ℕ) (v : ℝ) : ℝ :=
  kernelPoly (fun k => (100/111)*(-(89/222 : ℝ))^k) m v

private theorem linearKernel_111_normalized {v : ℝ} (hv : 0 ≤ v) :
    linearKernel (111/100) v = (100/111)/(1+(89/222)*v) := by
  have hd := kernelDenom_pos (by norm_num : (0 : ℝ)<111/100) (by norm_num) hv
  have hn : (1 : ℝ)+(89/222)*v > 0 := by positivity
  unfold linearKernel kernelDenom at *
  field_simp
  <;> ring

private theorem reciprocal_septic_lower {t : ℝ} (ht : 0 ≤ t) :
    1-t+t^2-t^3+t^4-t^5+t^6-t^7 ≤ 1/(1+t) := by
  apply (le_div_iff₀ (by linarith : 0 < 1+t)).mpr
  nlinarith [pow_nonneg ht 8]

private theorem reciprocal_octic_upper {t : ℝ} (ht : 0 ≤ t) :
    1/(1+t) ≤ 1-t+t^2-t^3+t^4-t^5+t^6-t^7+t^8 := by
  apply (div_le_iff₀ (by linarith : 0 < 1+t)).mpr
  nlinarith [pow_nonneg ht 9]

private theorem linearKernel_111_degree8_bounds {v : ℝ} (hv : 0 ≤ v) :
    kernelPoly111 7 v ≤ linearKernel (111/100) v ∧
    linearKernel (111/100) v ≤ kernelPoly111 8 v := by
  have ht : (0 : ℝ) ≤ (89/222)*v := by positivity
  have hl := mul_le_mul_of_nonneg_left (reciprocal_septic_lower ht) (by norm_num : (0 : ℝ) ≤ 100/111)
  have hu := mul_le_mul_of_nonneg_left (reciprocal_octic_upper ht) (by norm_num : (0 : ℝ) ≤ 100/111)
  rw [linearKernel_111_normalized hv]
  norm_num [kernelPoly111,kernelPoly,Finset.sum_range_succ,div_eq_mul_inv] at *
  constructor <;> nlinarith

theorem log_moment_enclosure :
    -(823801/1000000 : ℝ) ≤ linearKernelLogIntegral (111/100) ∧
      linearKernelLogIntegral (111/100) ≤ -(823792/1000000 : ℝ) := by
  have hl := kernelPoly_log_integrable (fun k => (100/111)*(-(89/222 : ℝ))^k) 8
  have hu := kernelPoly_log_integrable (fun k => (100/111)*(-(89/222 : ℝ))^k) 7
  have hI := affineLogKernel_intervalIntegrable (by norm_num : (0 : ℝ)<111/100)
    (by norm_num) (a:=0) (b:=1) (by norm_num) (by norm_num) 0 1
  simp only [zero_add,one_mul] at hI
  have hlo := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0 : ℝ) ≤ 1) hl hI (by
    intro v hv
    have h := mul_le_mul_of_nonpos_right (linearKernel_111_degree8_bounds hv.1.le).2
      (Real.log_nonpos hv.1.le hv.2.le)
    simpa only [kernelPoly111,mul_comm] using h)
  have hup := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0 : ℝ) ≤ 1) hI hu (by
    intro v hv
    have h := mul_le_mul_of_nonpos_right (linearKernel_111_degree8_bounds hv.1.le).1
      (Real.log_nonpos hv.1.le hv.2.le)
    simpa only [kernelPoly111,mul_comm] using h)
  rw [kernelPoly_log_integral] at hlo hup
  norm_num [Finset.sum_range_succ] at hlo hup
  change _ ≤ linearKernelLogIntegral (111/100) at hlo
  change linearKernelLogIntegral (111/100) ≤ _ at hup
  constructor <;> linarith

theorem kernel_moment_enclosure :
    (757562/1000000 : ℝ) ≤ linearKernelIntegral (111/100) ∧
      linearKernelIntegral (111/100) ≤ 757564/1000000 := by
  have h := rational_log_certificate (x:=311/222) (q:=311/222)
    (lo:=3371155/10000000) (hi:=3371156/10000000) 0 24
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,
      rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,
      rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  rw [linearKernelIntegral_formula (by norm_num) (by norm_num)]
  norm_num at h ⊢
  constructor <;> linarith

theorem log_scale_enclosure : (1789424:ℝ)/10^6 ≤ Real.log siftingScale ∧ Real.log siftingScale ≤ (1789425:ℝ)/10^6 := by
  have h := rational_log_certificate (x:=748251/125000) (q:=748251/1000000)
    (lo:=1789424/1000000) (hi:=1789425/1000000) 3 24
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,
      rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,
      rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num [siftingScale] at h ⊢
  exact h

end TwinBrunSieve.Certificate74
