import JacobsthalFormal.SupportLogWeightedTailV215
import JacobsthalFormal.PrimeWeightedTailConstantsV215
import JacobsthalFormal.MertensHarmonicEndpointsV224

/-! A two-sided elementary oscillation estimate for the centered prime harmonic
sum. All weighted-prime inputs are existing proved theorems. No global harmonic
error hypothesis, limit identification, or new finite cutoff is used. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory intervalIntegral Set
open scoped BigOperators
noncomputable section

/-- Lower counterpart of the existing decreasing-weight Abel estimate. -/
theorem support_abel_lower_decreasing (c : ℕ → ℝ) {f G : ℝ → ℝ} {a b δ ε : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t)
    (hG : ∀ t ∈ Icc a b, DifferentiableAt ℝ G t)
    (hdf : ContinuousOn (deriv f) (Icc a b))
    (hdG : ContinuousOn (deriv G) (Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hdec : ∀ t ∈ Icc a b, deriv f t ≤ 0)
    (hlower : ∀ t ∈ Icc a b, -δ ≤ supportCumulative c t-G t)
    (hupper : supportCumulative c a-G a ≤ ε) :
    (∫ t in a..b, f t*deriv G t) - (ε+δ)*f a ≤
      ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k*c k := by
  have hGc : ContinuousOn G (Icc a b) := fun t ht => (hG t ht).continuousAt.continuousWithinAt
  have hdfi : IntervalIntegrable (deriv f) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hdf.integrableOn_Icc
  have hEi := support_abel_error_integrable c hab hGc hdf
  have hmono := integral_mono_on hab hEi (hdfi.mul_const (-δ))
    (fun t ht => mul_le_mul_of_nonpos_left (hlower t ht) (hdec t ht))
  rw [intervalIntegral.integral_mul_const, integral_deriv_eq_sub
    (fun t ht => hf t (by simpa only [Set.uIcc_of_le hab] using ht)) hdfi] at hmono
  have hb := mul_le_mul_of_nonneg_left (hlower b ⟨hab,le_rfl⟩) hfb
  have ha' := mul_le_mul_of_nonneg_left hupper hfa
  rw [support_abel_error_identity c ha hab hf hG hdf hdG]
  nlinarith

/-- With both cumulative error bounds, the interval error has both signs. -/
theorem support_abel_abs_decreasing (c : ℕ → ℝ) {f G : ℝ → ℝ} {a b δ ε : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t)
    (hG : ∀ t ∈ Icc a b, DifferentiableAt ℝ G t)
    (hdf : ContinuousOn (deriv f) (Icc a b))
    (hdG : ContinuousOn (deriv G) (Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hdec : ∀ t ∈ Icc a b, deriv f t ≤ 0)
    (hlower : ∀ t ∈ Icc a b, -δ ≤ supportCumulative c t-G t)
    (hupper : ∀ t ∈ Icc a b, supportCumulative c t-G t ≤ ε) :
    |(∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k*c k) -
      (∫ t in a..b, f t*deriv G t)| ≤ (ε+δ)*f a := by
  have hL := support_abel_lower_decreasing c ha hab hf hG hdf hdG hfa hfb hdec
    hlower (hupper a ⟨le_rfl,hab⟩)
  have hU := support_abel_upper_decreasing c ha hab hf hG hdf hdG hfa hfb hdec
    hupper (hlower a ⟨le_rfl,hab⟩)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The reciprocal logarithm is the Abel test weight. -/
theorem mertens_inv_log_hasDeriv {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x : ℝ => 1/Real.log x) (-(1/(t*(Real.log t)^2))) t := by
  have ht0 : t ≠ 0 := by linarith
  have hL : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  convert (hasDerivAt_const t (1:ℝ)).div (Real.hasDerivAt_log ht0) hL using 1 <;> field_simp <;> ring

theorem mertens_inv_log_deriv_continuous {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (deriv (fun x : ℝ => 1/Real.log x)) (Icc a b) := by
  apply support_div_log_deriv_continuous ha
  · intro t _; exact differentiableAt_const 1
  · simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Icc a b))

/-- Exact integral of the smooth main term. -/
theorem mertens_loglog_integral {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in a..b, (1/Real.log t)*deriv Real.log t) =
      Real.log (Real.log b) - Real.log (Real.log a) := by
  have hf : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => Real.log (Real.log x)+0) (1/(t*Real.log t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact support_loglog_hasDeriv (ha.trans_le ht.1)
  have hc : ContinuousOn (fun t : ℝ => 1/(t*Real.log t)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    apply continuousOn_const.div (continuousOn_id.mul (continuousOn_id.log ?_)) ?_
    · intro t ht; change t ≠ 0; linarith [ht.1]
    · intro t ht; change t*Real.log t ≠ 0
      exact mul_ne_zero (by linarith [ht.1]) (Real.log_pos (ha.trans_le ht.1)).ne'
  have he : (fun t : ℝ => (1/Real.log t)*deriv Real.log t) =
      (fun t : ℝ => 1/(t*Real.log t)) := by
    funext t; rw [Real.deriv_log]; ring
  rw [he]
  simpa using integral_eq_sub_of_hasDerivAt hf hc.intervalIntegrable

private theorem cumulative_window (c : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    supportCumulative c b = supportCumulative c a + ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, c k := by
  have hfloor := Nat.floor_le_floor hab
  have he : Finset.Icc 0 ⌊b⌋₊ = Finset.Icc 0 ⌊a⌋₊ ∪ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hd : Disjoint (Finset.Icc 0 ⌊a⌋₊) (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊) := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'; simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk hk'; omega
  unfold supportCumulative
  rw [he,Finset.sum_union hd]

/-- Centering removes the smooth log-log main term. -/
def mertensCenteredHarmonic (t : ℝ) : ℝ := supportPrimeHarmonic t - Real.log (Real.log t)

theorem mertensCenteredHarmonic_sub {a b : ℝ} (hab : a ≤ b) :
    mertensCenteredHarmonic b - mertensCenteredHarmonic a =
      (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (1/Real.log k)*primeLogWeight k) -
        (Real.log (Real.log b)-Real.log (Real.log a)) := by
  have he : (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (1/Real.log k)*primeLogWeight k) =
      ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, supportPrimeReciprocal k := by
    rw [← supportPrimeWeighted_logWeight_eq (f := fun _ => 1), supportPrimeWeighted_eq]
    simp
  rw [he]
  have h := cumulative_window supportPrimeReciprocal hab
  change supportPrimeHarmonic b = supportPrimeHarmonic a + _ at h
  unfold mertensCenteredHarmonic
  linarith

/-- Uniform two-sided interval control, with a tunable elementary constant. -/
theorem mertensCenteredHarmonic_oscillation {m : ℕ} (hm : 1 ≤ m)
    {a b : ℝ} (ha : 36288 ≤ a) (hab : a ≤ b) :
    |mertensCenteredHarmonic b-mertensCenteredHarmonic a| ≤ primeLogTailWidth m / Real.log a := by
  have ha1 : 1 < a := by linarith
  have hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ (fun x => 1/Real.log x) t :=
    fun t ht => (mertens_inv_log_hasDeriv (ha1.trans_le ht.1)).differentiableAt
  have hG : ∀ t ∈ Icc a b, DifferentiableAt ℝ Real.log t :=
    fun t ht => (Real.hasDerivAt_log (by linarith [ht.1])).differentiableAt
  have hdG : ContinuousOn (deriv Real.log) (Icc a b) := by
    have hc : ContinuousOn (fun t : ℝ => 1/t) (Icc a b) :=
      continuousOn_const.div continuousOn_id (fun t ht => by change t ≠ 0; linarith [ht.1])
    apply hc.congr
    intro t ht
    simpa only [one_div] using (Real.hasDerivAt_log (by linarith [ht.1] : t ≠ 0)).deriv
  have hdec : ∀ t ∈ Icc a b, deriv (fun x : ℝ => 1/Real.log x) t ≤ 0 := by
    intro t ht
    rw [(mertens_inv_log_hasDeriv (ha1.trans_le ht.1)).deriv]
    exact neg_nonpos.mpr (div_nonneg (by norm_num)
      (mul_nonneg (by linarith [ht.1]) (sq_nonneg _)))
  have h := support_abel_abs_decreasing primeLogWeight (G := Real.log)
    (δ := 1+(primePowerCorrection m+primePowerTailPotential m)) (ε := -(337/1000))
    (by linarith) hab hf hG (mertens_inv_log_deriv_continuous ha1) hdG
    (div_nonneg (by norm_num) (Real.log_pos ha1).le)
    (div_nonneg (by norm_num) (Real.log_pos (ha1.trans_le hab)).le) hdec
    (fun t ht => by have h := primeLogWeight_cumulative_lower hm (show 1 ≤ t by linarith [ht.1]); linarith)
    (fun t ht => by have h := primeLogWeight_cumulative_upper (ha.trans ht.1); linarith)
  rw [mertens_loglog_integral ha1 hab, ← mertensCenteredHarmonic_sub hab] at h
  convert h using 1
  dsimp [primeLogTailWidth]
  ring

/-- An explicit vanishing oscillation bound, valid for all real endpoints. -/
theorem mertensCenteredHarmonic_oscillation_numeric {a b : ℝ}
    (ha : 36288 ≤ a) (hab : a ≤ b) :
    |mertensCenteredHarmonic b-mertensCenteredHarmonic a| ≤ (151/100)/Real.log a :=
  (mertensCenteredHarmonic_oscillation (m := 47) (by norm_num) ha hab).trans
    (div_le_div_of_nonneg_right primeLogTailWidth47_upper (Real.log_nonneg (by linarith)))

end
end JacobsthalFormal
