import JacobsthalFormal.MertensLaplaceDominationV224
import JacobsthalFormal.MertensProductConvergenceV224

/-! Identification of the actual harmonic limit with the correction-series
constant. The two evaluations of the Dirichlet boundary are independent. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section

/-- Exact decomposition into the limiting constant and an integrable error. -/
theorem mertensPrimeDirichlet_laplace_centered {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    mertensPrimeDirichletSum (1+ε)+Real.log ε =
      (∫ x : ℝ in Ioi 0, mertensLaplaceError ε x*Real.exp (-x)) +
        (mertensHarmonicLimit-Real.eulerMascheroniConstant) := by
  have herr := mertensLaplaceError_integrable hε hε1
  have hc := (mertens_exp_neg_integrable 0).const_mul (mertensHarmonicLimit-Real.log ε)
  have he : (fun x : ℝ => mertensPrimeHarmonicBelow (Real.exp (x/ε))*Real.exp (-x)) =ᵐ[
      volume.restrict (Ioi 0)] (fun x => mertensLaplaceError ε x*Real.exp (-x) +
      Real.log x*Real.exp (-x) + (mertensHarmonicLimit-Real.log ε)*Real.exp (-x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    dsimp [mertensLaplaceError]
    rw [Real.log_div hx0 hε.ne']
    ring
  have hi := integral_congr_ae he
  have hsum : IntegrableOn (fun x : ℝ => mertensLaplaceError ε x*Real.exp (-x) +
      Real.log x*Real.exp (-x)) (Ioi 0) := herr.add mertens_log_exp_integrable
  rw [integral_add hsum hc,
    integral_add herr mertens_log_exp_integrable,
    MeasureTheory.integral_const_mul, integral_exp_neg_Ioi_zero, mertens_log_exp_integral,
    ← mertensPrimeDirichlet_laplace_identity hε] at hi
  linarith

/-- Abelian comparison: the harmonic limit fixes the smoothed constant. -/
theorem mertensPrimeDirichlet_boundary_from_harmonic :
    Tendsto (fun ε : ℝ => mertensPrimeDirichletSum (1+ε)+Real.log ε) (𝓝[>] 0)
      (𝓝 (mertensHarmonicLimit-Real.eulerMascheroniConstant)) := by
  have h := mertensLaplaceError_integral_tendsto.add_const
    (mertensHarmonicLimit-Real.eulerMascheroniConstant)
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with ε hε hε1
  exact (mertensPrimeDirichlet_laplace_centered hε (le_of_lt hε1)).symm

/-- The independently defined constants are equal. No asymptotic is assumed. -/
theorem mertensHarmonicLimit_eq_primeConstant :
    mertensHarmonicLimit = mertensPrimeConstant :=
  mertensPrimeDirichlet_harmonic_limit_iff.mp mertensPrimeDirichlet_boundary_from_harmonic

/-- Inclusive prime harmonic asymptotic for the exact series-defined B. -/
theorem mertensPrimeConstant_harmonic_tendsto :
    Tendsto (fun t : ℝ => supportPrimeHarmonic t-Real.log (Real.log t)) atTop
      (𝓝 mertensPrimeConstant) := by
  change Tendsto mertensCenteredHarmonic atTop (𝓝 mertensPrimeConstant)
  rw [← mertensHarmonicLimit_eq_primeConstant]
  exact mertensCenteredHarmonic_tendsto

theorem mertensPrimeConstant_harmonic_error_tendsto :
    Tendsto (supportPrimeError mertensPrimeConstant) atTop (𝓝 0) :=
  mertensPrimeConstant_limit_iff.mpr mertensHarmonicLimit_eq_primeConstant

/-- The explicit error estimate now has the canonical center B. -/
theorem mertensPrimeConstant_harmonic_error_numeric {t : ℝ} (ht : 36288 ≤ t) :
    |supportPrimeHarmonic t-(Real.log (Real.log t)+mertensPrimeConstant)| ≤
      (151/100)/Real.log t := by
  simpa only [mertensHarmonicLimit_eq_primeConstant] using mertensHarmonicLimit_error_numeric ht

theorem mertensPrimeConstant_harmonic_error_below {u : ℝ} (hu : 36288 < u) :
    |supportPrimeErrorBelow mertensPrimeConstant u| ≤ (151/100)/Real.log u := by
  simpa only [mertensHarmonicLimit_eq_primeConstant] using mertensHarmonicLimit_error_below hu

/-- Classical Mertens normalization for the actual strict Euler product. -/
theorem mertensPrime_classical_product_tendsto :
    Tendsto (fun u : ℝ => mertensPrimeEulerBelow u/Real.log u) atTop
      (𝓝 (Real.exp Real.eulerMascheroniConstant)) :=
  mertensPrime_normalization_iff_constant.mpr mertensHarmonicLimit_eq_primeConstant

theorem mertensPrime_classical_log_product_tendsto :
    Tendsto (fun u : ℝ => Real.log (mertensPrimeEulerBelow u)-Real.log (Real.log u))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
  simpa only [mertensHarmonicLimit_eq_primeConstant, add_sub_cancel_left] using
    mertensPrime_log_normalized_tendsto

/-- A coarse explicit global tail bound; the sharper RS/BJS rates are separate. -/
theorem mertensPrime_classical_log_product_error {u : ℝ} (hu : 36288 < u) :
    |Real.log (mertensPrimeEulerBelow u)-Real.log (Real.log u)-Real.eulerMascheroniConstant| ≤
      (151/100)/Real.log u + 1/(2*(u-1)) := by
  simpa only [mertensHarmonicLimit_eq_primeConstant, add_sub_cancel_left] using
    mertensPrime_log_normalized_error hu

end
end JacobsthalFormal
