import JacobsthalFormal.PrimeWeightedRealV215
import JacobsthalFormal.SupportPrimeHarmonicV215
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory intervalIntegral
open scoped BigOperators
noncomputable section

/-- Divide the test weight by log before switching from reciprocal to log-weighted primes. -/
theorem supportPrimeWeighted_logWeight_eq (a b : ℝ) (f : ℝ → ℝ) :
    supportPrimeWeighted a b f =
      ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (f p/Real.log p)*primeLogWeight p := by
  unfold supportPrimeWeighted supportPrimeWindow
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  unfold primeLogWeight
  split_ifs with hprime
  · have hlog : Real.log (p:ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hprime.one_lt : (1:ℝ)<p)).ne'
    field_simp
  · simp

/-- An unconditional reciprocal-prime comparison beyond 36288. The monotonicity
condition belongs to f/log, not f. No global harmonic-error conjecture is used. -/
theorem supportPrimeWeighted_log_tail_increasing {m : ℕ} (hm : 1 ≤ m)
    {a b : ℝ} {f : ℝ → ℝ} (ha : 36288 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun x => f x/Real.log x) t)
    (hdf : ContinuousOn (deriv (fun x => f x/Real.log x)) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hinc : ∀ t ∈ Set.Icc a b, 0 ≤ deriv (fun x => f x/Real.log x) t) :
    supportPrimeWeighted a b f ≤ (∫ t in a..b, f t/(t*Real.log t)) +
      primeLogTailWidth m*f b/Real.log b := by
  have h := primeLogWeighted_upper_increasing hm ha hab hf hdf
    (div_nonneg hfa (Real.log_nonneg (by linarith)))
    (div_nonneg hfb (Real.log_nonneg (by linarith))) hinc
  rw [← supportPrimeWeighted_logWeight_eq] at h
  convert h using 1
  congr 1
  · congr 1
    ext t
    ring
  · ring

theorem supportPrimeWeighted_log_tail_decreasing {m : ℕ} (hm : 1 ≤ m)
    {a b : ℝ} {f : ℝ → ℝ} (ha : 36288 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun x => f x/Real.log x) t)
    (hdf : ContinuousOn (deriv (fun x => f x/Real.log x)) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hdec : ∀ t ∈ Set.Icc a b, deriv (fun x => f x/Real.log x) t ≤ 0) :
    supportPrimeWeighted a b f ≤ (∫ t in a..b, f t/(t*Real.log t)) +
      primeLogTailWidth m*f a/Real.log a := by
  have h := primeLogWeighted_upper_decreasing hm ha hab hf hdf
    (div_nonneg hfa (Real.log_nonneg (by linarith)))
    (div_nonneg hfb (Real.log_nonneg (by linarith))) hdec
  rw [← supportPrimeWeighted_logWeight_eq] at h
  convert h using 1
  congr 1
  · congr 1
    ext t
    ring
  · ring

/-- A generic calculus helper for the transformed prime-sum weight. -/
theorem support_div_log_deriv_continuous {a b : ℝ} {f : ℝ → ℝ} (ha : 1<a)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b)) :
    ContinuousOn (deriv (fun t => f t/Real.log t)) (Set.Icc a b) := by
  have hfc : ContinuousOn f (Set.Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hlog : ContinuousOn Real.log (Set.Icc a b) :=
    continuousOn_id.log (fun t ht => by change t≠0; linarith [ht.1])
  have hinv : ContinuousOn (fun t : ℝ => 1/t) (Set.Icc a b) :=
    continuousOn_const.div continuousOn_id (fun t ht => by change t≠0; linarith [ht.1])
  have hc := ((hdf.mul hlog).sub (hfc.mul hinv)).div (hlog.pow 2)
    (fun t ht => pow_ne_zero 2 (Real.log_pos (ha.trans_le ht.1)).ne')
  apply hc.congr
  intro t ht
  change deriv (fun t => f t / Real.log t) t =
    (deriv f t * Real.log t - f t * (1 / t)) / Real.log t ^ 2
  have hd := ((hf t ht).hasDerivAt.div (Real.hasDerivAt_log (by linarith [ht.1]))
    (Real.log_pos (ha.trans_le ht.1)).ne').deriv
  change deriv (fun z : ℝ => f z / Real.log z) t =
    (deriv f t * Real.log t - f t * t⁻¹) / Real.log t ^ 2 at hd
  simpa only [one_div] using hd
end
end JacobsthalFormal
