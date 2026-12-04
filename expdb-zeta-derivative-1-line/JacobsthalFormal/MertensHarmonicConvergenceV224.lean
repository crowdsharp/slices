import JacobsthalFormal.MertensHarmonicOscillationV224
import Mathlib.Topology.MetricSpace.Cauchy

/-! Unconditional convergence of the centered prime harmonic sum. The limit is
named separately from the correction-series constant: equality of those two
constants is a further theorem, and is not silently assumed here. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter Set
open scoped Topology
noncomputable section

/-- The explicit oscillation budget tends to zero along all real endpoints. -/
theorem mertensHarmonicBudget_tendsto_zero :
    Tendsto (fun t : ℝ => (151/100)/Real.log t) atTop (𝓝 0) :=
  Real.tendsto_log_atTop.const_div_atTop (151/100)

/-- Cauchy control at infinity, with real rather than just integer indexing. -/
theorem mertensCenteredHarmonic_cauchy : CauchySeq mertensCenteredHarmonic := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have he : ∀ᶠ t : ℝ in atTop, (151/100)/Real.log t < ε :=
    mertensHarmonicBudget_tendsto_zero.eventually (gt_mem_nhds hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop (36288:ℝ)).and he)
  refine ⟨N,?_⟩
  intro a ha b hb
  rw [Real.dist_eq]
  rcases le_total b a with hba | hab
  · exact (mertensCenteredHarmonic_oscillation_numeric (hN b hb).1 hba).trans_lt (hN b hb).2
  · rw [abs_sub_comm]
    exact (mertensCenteredHarmonic_oscillation_numeric (hN a ha).1 hab).trans_lt (hN a ha).2

/-- Elementary Mertens convergence, before identifying the constant. -/
theorem mertensCenteredHarmonic_exists_limit :
    ∃ C : ℝ, Tendsto mertensCenteredHarmonic atTop (𝓝 C) :=
  cauchySeq_tendsto_of_complete mertensCenteredHarmonic_cauchy

/-- The actual harmonic limit, introduced only after proving existence. -/
def mertensHarmonicLimit : ℝ := Classical.choose mertensCenteredHarmonic_exists_limit

theorem mertensCenteredHarmonic_tendsto :
    Tendsto mertensCenteredHarmonic atTop (𝓝 mertensHarmonicLimit) :=
  Classical.choose_spec mertensCenteredHarmonic_exists_limit

theorem mertensHarmonicLimit_unique {C : ℝ}
    (hC : Tendsto mertensCenteredHarmonic atTop (𝓝 C)) : C = mertensHarmonicLimit :=
  tendsto_nhds_unique hC mertensCenteredHarmonic_tendsto

/-- Sending the upper endpoint to infinity preserves the explicit error. -/
theorem mertensHarmonicLimit_error {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 36288 ≤ t) :
    |mertensCenteredHarmonic t-mertensHarmonicLimit| ≤ primeLogTailWidth m / Real.log t := by
  have h := le_of_tendsto ((mertensCenteredHarmonic_tendsto.sub_const (mertensCenteredHarmonic t)).abs)
    ((eventually_ge_atTop t).mono (fun u hu => mertensCenteredHarmonic_oscillation hm ht hu))
  simpa only [abs_sub_comm] using h

/-- An unconditional O(1/log(t)) bound around the actual harmonic limit. -/
theorem mertensHarmonicLimit_error_numeric {t : ℝ} (ht : 36288 ≤ t) :
    |supportPrimeHarmonic t - (Real.log (Real.log t)+mertensHarmonicLimit)| ≤
      (151/100)/Real.log t := by
  have h := (mertensHarmonicLimit_error (m := 47) (by norm_num) ht).trans
    (div_le_div_of_nonneg_right primeLogTailWidth47_upper (Real.log_nonneg (by linarith)))
  convert h using 1
  dsimp [mertensCenteredHarmonic]
  congr 1
  ring

/-- Centering at any B makes the residual limit explicit. -/
theorem supportPrimeError_tendsto_atTop (B : ℝ) :
    Tendsto (supportPrimeError B) atTop (𝓝 (mertensHarmonicLimit-B)) := by
  convert mertensCenteredHarmonic_tendsto.sub_const B using 1
  funext t
  dsimp [supportPrimeError, mertensCenteredHarmonic]
  ring

/-- The exact identification still needed for the series-defined constant. -/
theorem mertensPrimeConstant_limit_iff :
    Tendsto (supportPrimeError mertensPrimeConstant) atTop (𝓝 0) ↔
      mertensHarmonicLimit = mertensPrimeConstant := by
  constructor
  · intro h
    have he := tendsto_nhds_unique (supportPrimeError_tendsto_atTop mertensPrimeConstant) h
    exact sub_eq_zero.mp he
  · intro h
    simpa only [h, sub_self] using supportPrimeError_tendsto_atTop mertensPrimeConstant

/-- Strict-cutoff endpoints retain the same constant and error coefficient. -/
theorem mertensHarmonicLimit_error_below {u : ℝ} (hu : 36288 < u) :
    |supportPrimeErrorBelow mertensHarmonicLimit u| ≤ (151/100)/Real.log u := by
  apply abs_le.mpr
  constructor
  · apply supportPrimeErrorBelow_lower_div_log (a := 36288) (by linarith) hu
    intro t ht
    exact (abs_le.mp (mertensHarmonicLimit_error_numeric ht.1.le)).1
  · exact (supportPrimeErrorBelow_le_inclusive mertensHarmonicLimit u).trans
      (abs_le.mp (mertensHarmonicLimit_error_numeric hu.le)).2

/-- The strict-cutoff harmonic sum converges to the same limit. -/
theorem mertensCenteredHarmonicBelow_tendsto :
    Tendsto (fun u : ℝ => mertensPrimeHarmonicBelow u - Real.log (Real.log u))
      atTop (𝓝 mertensHarmonicLimit) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : ∀ᶠ t : ℝ in atTop, (151/100)/Real.log t < ε :=
    mertensHarmonicBudget_tendsto_zero.eventually (gt_mem_nhds hε)
  filter_upwards [eventually_gt_atTop (36288:ℝ),he] with u hu hεu
  have h := (mertensHarmonicLimit_error_below hu).trans_lt hεu
  rw [Real.dist_eq]
  convert h using 1
  dsimp [supportPrimeErrorBelow]
  congr 1
  ring

end
end JacobsthalFormal
