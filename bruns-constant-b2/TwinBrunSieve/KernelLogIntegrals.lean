import TwinBrunSieve.LinearKernel
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Integrable logarithmic kernels and the endpoint correction at zero. -/
namespace TwinBrunSieve
open MeasureTheory
set_option maxHeartbeats 2000000

noncomputable def linearKernelIntegral (θ : ℝ) : ℝ := ∫ v in (0 : ℝ)..1, linearKernel θ v
noncomputable def linearKernelLogIntegral (θ : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, Real.log v*linearKernel θ v

theorem linearKernel_continuousOn {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 2) :
    ContinuousOn (linearKernel θ) (Set.Ici 0) := by
  apply continuousOn_const.div
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
  intro v hv
  exact (kernelDenom_pos hθ hθ2 hv).ne'

theorem linearKernel_intervalIntegrable {θ a b : ℝ}
    (hθ : 0 < θ) (hθ2 : θ < 2) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (linearKernel θ) volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  exact (linearKernel_continuousOn hθ hθ2).mono (fun v hv => ha.trans hv.1)

theorem affineLogKernel_intervalIntegrable {θ a b : ℝ}
    (hθ : 0 < θ) (hθ2 : θ < 2) (ha : 0 ≤ a) (hab : a ≤ b) (A B : ℝ) :
    IntervalIntegrable (fun v : ℝ => (A+B*Real.log v)*linearKernel θ v) volume a b := by
  have hl : IntervalIntegrable (fun v : ℝ => A+B*Real.log v) volume a b :=
    intervalIntegrable_const.add (intervalIntegral.intervalIntegrable_log'.const_mul B)
  apply hl.mul_continuousOn
  apply (linearKernel_continuousOn hθ hθ2).mono
  intro v hv
  rw [Set.uIcc_of_le hab] at hv
  exact ha.trans hv.1

theorem linearKernelIntegral_formula {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 2) :
    linearKernelIntegral θ = 2/(2-θ)*Real.log ((2+θ)/(2*θ)) :=
  linearKernel_integral hθ hθ2

theorem linearKernelLogIntegral_nonpos {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 2) :
    linearKernelLogIntegral θ ≤ 0 := by
  have hi := affineLogKernel_intervalIntegrable hθ hθ2 (a:=0) (b:=1) (by norm_num) (by norm_num) 0 1
  simp only [zero_add,one_mul] at hi
  have h := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0 : ℝ) ≤ 1)
    hi (intervalIntegrable_const (c:=(0 : ℝ))) (fun v hv =>
      mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hv.1.le hv.2.le)
        (linearKernel_bounds hθ hθ2 hv.1.le).1.le)
  simpa [linearKernelLogIntegral] using h

theorem linearLogKernel_integral {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 2) (a b L : ℝ) :
    (∫ v in (0 : ℝ)..1, (2*a*(L+Real.log v)+b)*linearKernel θ v) =
      (2*a*L+b)*linearKernelIntegral θ+2*a*linearKernelLogIntegral θ := by
  have hk := linearKernel_intervalIntegrable hθ hθ2 (a:=0) (b:=1) (by norm_num) (by norm_num)
  have hl := affineLogKernel_intervalIntegrable hθ hθ2 (a:=0) (b:=1) (by norm_num) (by norm_num) 0 1
  simp only [zero_add,one_mul] at hl
  have he : (fun v : ℝ => (2*a*(L+Real.log v)+b)*linearKernel θ v) =
      fun v => (2*a*L+b)*linearKernel θ v+2*a*(Real.log v*linearKernel θ v) := by
    funext v; ring
  rw [he,intervalIntegral.integral_add (hk.const_mul _) (hl.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  rfl

theorem logCutoff_integral {Q : ℝ} (hQ : 0 < Q) :
    (∫ v in (0 : ℝ)..(1/Q), (Real.log Q+Real.log v)) = -(1/Q) := by
  rw [intervalIntegral.integral_add intervalIntegrable_const intervalIntegral.intervalIntegrable_log',
    intervalIntegral.integral_const,integral_log]
  simp only [sub_zero,zero_mul,Real.log_zero,mul_zero,add_zero,smul_eq_mul,Real.log_div,
    Real.log_one,zero_sub,one_div,Real.log_inv]
  ring

theorem logCutoff_nonpos {Q v : ℝ} (hQ : 0 < Q) (hv : 0 < v) (hvQ : v ≤ 1/Q) :
    Real.log Q+Real.log v ≤ 0 := by
  have h := Real.log_le_log hv hvQ
  rw [Real.log_div one_ne_zero hQ.ne',Real.log_one] at h
  linarith

/-- The removable endpoint is handled by integration over the open interval. -/
theorem small_kernel_correction_lower {θ Q a b c : ℝ}
    (hθ : 0 < θ) (hθ2 : θ < 2) (hQ : 1 ≤ Q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    -(2*a+c)/(θ*Q) ≤
      (∫ v in (0 : ℝ)..(1/Q), (2*a*(Real.log Q+Real.log v)+b)*linearKernel θ v)-
        c*(1-linearWeight θ (1/Q)) := by
  have hQ0 : 0 < Q := by linarith
  have hq0 : 0 < 1/Q := one_div_pos.mpr hQ0
  have hG := affineLogKernel_intervalIntegrable hθ hθ2 (a:=0) (b:=1/Q)
    (by norm_num) hq0.le (2*a*Real.log Q+b) (2*a)
  have hG' : IntervalIntegrable (fun v : ℝ =>
      (2*a*(Real.log Q+Real.log v)+b)*linearKernel θ v) volume 0 (1/Q) := by
    convert hG using 1
    funext v; ring
  have hL : IntervalIntegrable (fun v : ℝ => (2*a/θ)*(Real.log Q+Real.log v)) volume 0 (1/Q) :=
    (intervalIntegrable_const.add intervalIntegral.intervalIntegrable_log').const_mul _
  have hpoint (v : ℝ) (hv : v ∈ Set.Ioo (0 : ℝ) (1/Q)) :
      (2*a/θ)*(Real.log Q+Real.log v) ≤
        (2*a*(Real.log Q+Real.log v)+b)*linearKernel θ v := by
    have hlog := logCutoff_nonpos hQ0 hv.1 hv.2.le
    have hk := linearKernel_bounds hθ hθ2 hv.1.le
    have hm := mul_le_mul_of_nonpos_left hk.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog)
    have hbK := mul_nonneg hb hk.1.le
    simp only [div_eq_mul_inv,one_mul] at hm ⊢
    nlinarith
  have hI := intervalIntegral.integral_mono_on_of_le_Ioo hq0.le hL hG' hpoint
  rw [intervalIntegral.integral_const_mul,logCutoff_integral hQ0] at hI
  have hw : 1-linearWeight θ (1/Q) ≤ (1/θ)*(1/Q) := by
    apply (div_le_iff₀ hq0).mp
    rw [linearKernel_identity hθ hθ2 hq0]
    exact (linearKernel_bounds hθ hθ2 hq0.le).2
  have hwc := mul_le_mul_of_nonneg_left hw hc
  have he : -(2*a+c)/(θ*Q) = (2*a/θ)*(-(1/Q))-c*((1/θ)*(1/Q)) := by
    field_simp
    <;> ring
  rw [he]
  linarith

end TwinBrunSieve
