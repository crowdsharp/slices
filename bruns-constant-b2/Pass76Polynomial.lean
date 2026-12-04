import Pass76Abel
import TwinBrunSieve.KernelLogIntegrals

namespace TwinBrunSieve.Certificate76
open MeasureTheory
set_option maxHeartbeats 2000000

noncomputable def quadraticLog (a b c L v : ℝ) : ℝ :=
  a*(L+Real.log v)^2+b*(L+Real.log v)+c
noncomputable def quadraticLogSlope (a b L v : ℝ) : ℝ := (2*a*(L+Real.log v)+b)/v
noncomputable def polynomialAbelMain (θ Q a b c : ℝ) : ℝ :=
  (a*(Real.log Q)^2+b*Real.log Q+c)*linearWeight θ 1-
    ∫ v in (1/Q)..1, quadraticLog a b c (Real.log Q) v*linearWeightSlope θ v

theorem quadraticLog_hasDerivAt (a b c L : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (quadraticLog a b c L) (quadraticLogSlope a b L v) v := by
  have h := ((Real.hasDerivAt_log hv.ne').const_add L)
  have hh := (((h.pow 2).const_mul a).add (h.const_mul b)).add_const c
  convert hh using 1
  unfold quadraticLogSlope
  simp only [div_eq_mul_inv]
  ring

theorem quadraticLogSlope_continuousOn (a b L : ℝ) :
    ContinuousOn (quadraticLogSlope a b L) (Set.Ioi 0) := by
  unfold quadraticLogSlope
  fun_prop (disch := aesop)

theorem linearLogKernel_intervalIntegrable {θ u v : ℝ}
    (hθ : 0 < θ) (hθ2 : θ < 2) (hu : 0 ≤ u) (huv : u ≤ v) (a b L : ℝ) :
    IntervalIntegrable (fun t : ℝ => (2*a*(L+Real.log t)+b)*linearKernel θ t) volume u v := by
  convert affineLogKernel_intervalIntegrable hθ hθ2 hu huv (2*a*L+b) (2*a) using 1
  funext t; ring

/-- Integration by parts on [1/Q,1] never touches the logarithmic singularity. -/
theorem polynomialAbelMain_finite_identity {θ Q : ℝ}
    (hθ : 0 < θ) (hθ2 : θ < 2) (hQ : 1 ≤ Q) (a b c : ℝ) :
    polynomialAbelMain θ Q a b c = a*(Real.log Q)^2+b*Real.log Q+c-
      (∫ v in (1/Q)..1, (2*a*(Real.log Q+Real.log v)+b)*linearKernel θ v)-
        c*(1-linearWeight θ (1/Q)) := by
  have hQ0 : 0 < Q := by linarith
  have hq0 : 0 < 1/Q := one_div_pos.mpr hQ0
  have hq1 : 1/Q ≤ 1 := (div_le_iff₀ hQ0).mpr (by linarith)
  have hmem {v : ℝ} (hv : v ∈ Set.uIcc (1/Q) 1) : 0 < v := by
    rw [Set.uIcc_of_le hq1] at hv
    exact hq0.trans_le hv.1
  have hf (v : ℝ) (hv : v ∈ Set.uIcc (1/Q) 1) :=
    quadraticLog_hasDerivAt a b c (Real.log Q) (hmem hv)
  have hw (v : ℝ) (hv : v ∈ Set.uIcc (1/Q) 1) :
      HasDerivAt (linearWeight θ) (linearWeightSlope θ v) v :=
    linearWeight_hasDerivAt hθ hθ2 (hmem hv).le
  have hfi : IntervalIntegrable (quadraticLogSlope a b (Real.log Q)) volume (1/Q) 1 := by
    apply ContinuousOn.intervalIntegrable
    exact (quadraticLogSlope_continuousOn a b (Real.log Q)).mono (fun v hv => hmem hv)
  have hwi : IntervalIntegrable (linearWeightSlope θ) volume (1/Q) 1 := by
    apply ContinuousOn.intervalIntegrable
    exact (linearWeightSlope_continuousOn hθ hθ2).mono (fun v hv => (hmem hv).le)
  have hgi := linearLogKernel_intervalIntegrable hθ hθ2 hq0.le hq1 a b (Real.log Q)
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf hw hfi hwi
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hf hfi
  have hsplit : (∫ v in (1/Q)..1, quadraticLogSlope a b (Real.log Q) v*linearWeight θ v) =
      (∫ v in (1/Q)..1, quadraticLogSlope a b (Real.log Q) v)-
        (∫ v in (1/Q)..1, (2*a*(Real.log Q+Real.log v)+b)*linearKernel θ v) := by
    rw [← intervalIntegral.integral_sub hfi hgi]
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp only
    rw [← linearKernel_identity hθ hθ2 (hmem hv)]
    unfold quadraticLogSlope
    ring
  unfold polynomialAbelMain
  rw [hparts,hsplit,hFTC]
  simp only [quadraticLog,Real.log_one,add_zero,one_div,Real.log_inv,add_neg_cancel,
    zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
  ring

/-- Exact main polynomial plus its small-cutoff correction. -/
theorem polynomialAbelMain_full_identity {θ Q : ℝ}
    (hθ : 0 < θ) (hθ2 : θ < 2) (hQ : 1 ≤ Q) (a b c : ℝ) :
    polynomialAbelMain θ Q a b c =
      a*(Real.log Q)^2+(b-2*a*linearKernelIntegral θ)*Real.log Q+
        (c-b*linearKernelIntegral θ-2*a*linearKernelLogIntegral θ)+
      ((∫ v in (0 : ℝ)..(1/Q), (2*a*(Real.log Q+Real.log v)+b)*linearKernel θ v)-
        c*(1-linearWeight θ (1/Q))) := by
  have hQ0 : 0 < Q := by linarith
  have hq0 : 0 ≤ 1/Q := by positivity
  have hq1 : 1/Q ≤ 1 := (div_le_iff₀ hQ0).mpr (by linarith)
  have h0 := linearLogKernel_intervalIntegrable hθ hθ2 (by norm_num : (0 : ℝ) ≤ 0)
    hq0 a b (Real.log Q)
  have h1 := linearLogKernel_intervalIntegrable hθ hθ2 hq0 hq1 a b (Real.log Q)
  have hadd := intervalIntegral.integral_add_adjacent_intervals h0 h1
  rw [linearLogKernel_integral hθ hθ2] at hadd
  rw [polynomialAbelMain_finite_identity hθ hθ2 hQ]
  linarith

/-- The complete Abel polynomial lower bound, with a rigorous endpoint loss. -/
theorem polynomialAbelMain_lower {θ Q a b c : ℝ}
    (hθ : 0 < θ) (hθ2 : θ < 2) (hQ : 1 ≤ Q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a*(Real.log Q)^2+(b-2*a*linearKernelIntegral θ)*Real.log Q+
      (c-b*linearKernelIntegral θ-2*a*linearKernelLogIntegral θ)-(2*a+c)/(θ*Q) ≤
        polynomialAbelMain θ Q a b c := by
  rw [polynomialAbelMain_full_identity hθ hθ2 hQ]
  have h := small_kernel_correction_lower hθ hθ2 hQ ha hb hc
  rw [neg_div] at h
  linarith
end TwinBrunSieve.Certificate76
