import JacobsthalFormal.MertensHarmonicConvergenceV224

/-! Consequences for the actual Euler product. Its limit coefficient is stated
with the still-unidentified difference C-B visible. The classical coefficient
exp(gamma) is not asserted without proving C=B. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter
open scoped Topology
noncomputable section

/-- The entire uncomputed correction tail vanishes at real cutoffs. -/
theorem mertensPrimeCorrectionTail_tendsto_zero :
    Tendsto (fun u : ℝ => mertensPrimeCorrectionTail ⌈u⌉₊) atTop (𝓝 0) := by
  have hbudget : Tendsto (fun u : ℝ => 1/u) atTop (𝓝 0) :=
    tendsto_id.const_div_atTop (1:ℝ)
  apply squeeze_zero'
    ((eventually_ge_atTop (2:ℝ)).mono (fun u hu => (mertensPrimeCorrectionTail_real hu).1))
    ((eventually_ge_atTop (2:ℝ)).mono (fun u hu => ?_))
    hbudget
  exact (mertensPrimeCorrectionTail_real hu).2.trans
    (one_div_le_one_div_of_le (by linarith) (by linarith))

/-- The normalized logarithmic product has a limit with its coefficient explicit. -/
theorem mertensPrime_log_normalized_tendsto :
    Tendsto (fun u : ℝ => Real.log (mertensPrimeEulerBelow u)-Real.log (Real.log u))
      atTop (𝓝 (mertensHarmonicLimit + Real.eulerMascheroniConstant - mertensPrimeConstant)) := by
  have h := ((mertensCenteredHarmonicBelow_tendsto.add_const Real.eulerMascheroniConstant).sub_const
    mertensPrimeConstant).sub mertensPrimeCorrectionTail_tendsto_zero
  convert h using 1
  · funext u
    have he := mertensPrime_error_identity u
    dsimp [mertensPrimeErrorBelow] at he
    linarith
  · ring

/-- This is the actual finite Euler product, divided by log of its cutoff. -/
theorem mertensPrime_normalized_product_tendsto :
    Tendsto (fun u : ℝ => mertensPrimeEulerBelow u / Real.log u) atTop
      (𝓝 (Real.exp (mertensHarmonicLimit + Real.eulerMascheroniConstant - mertensPrimeConstant))) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp mertensPrime_log_normalized_tendsto
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℝ)] with u hu
  dsimp only [Function.comp_def]
  rw [Real.exp_sub, Real.exp_log (show 0 < mertensPrimeEulerBelow u from mertensPrimeEulerPrefix_pos ⌈u⌉₊),
    Real.exp_log (Real.log_pos (by linarith))]

/-- A quantitative form retaining the complete correction-tail cost. -/
theorem mertensPrime_log_normalized_error {u : ℝ} (hu : 36288 < u) :
    |(Real.log (mertensPrimeEulerBelow u)-Real.log (Real.log u)) -
      (mertensHarmonicLimit+Real.eulerMascheroniConstant-mertensPrimeConstant)| ≤
        (151/100)/Real.log u + 1/(2*(u-1)) := by
  have hH := abs_le.mp (mertensHarmonicLimit_error_below hu)
  have hT := mertensPrimeCorrectionTail_real (show 2 ≤ u by linarith)
  have he := mertensPrime_error_identity u
  dsimp [supportPrimeErrorBelow, mertensPrimeErrorBelow] at hH he
  apply abs_le.mpr
  constructor <;> linarith

/-- Exact remaining normalization theorem, equivalent to the constant identification. -/
theorem mertensPrime_normalization_iff_constant :
    Tendsto (fun u : ℝ => mertensPrimeEulerBelow u / Real.log u) atTop
      (𝓝 (Real.exp Real.eulerMascheroniConstant)) ↔
        mertensHarmonicLimit = mertensPrimeConstant := by
  constructor
  · intro h
    have he := Real.exp_injective (tendsto_nhds_unique mertensPrime_normalized_product_tendsto h)
    linarith
  · intro h
    have he : mertensHarmonicLimit+Real.eulerMascheroniConstant-mertensPrimeConstant =
        Real.eulerMascheroniConstant := by rw [h]; ring
    simpa only [he] using mertensPrime_normalized_product_tendsto

end
end JacobsthalFormal
