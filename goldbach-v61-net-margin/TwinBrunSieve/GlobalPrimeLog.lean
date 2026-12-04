import TwinBrunSieve.PrimeLogControl
import Mathlib.Analysis.SpecialFunctions.Log.Summable

namespace TwinBrunSieve
open Filter
open scoped BigOperators Topology

theorem primeKernelMoment_summable (k : ℕ) {s : ℝ} (hs : -(1/4 : ℝ) ≤ s) :
    Summable (fun p : Nat.Primes => primeKernelMoment k p s) :=
  Summable.of_norm_bounded _ (primeKernelMajorant_summable k)
    (fun p => primeKernelMoment_norm_bound k p hs)

theorem kernelPrimeLog_summable {s : ℝ} (hs : -(1/4 : ℝ) ≤ s) :
    Summable (fun p : Nat.Primes => kernelPrimeLog p s) := by
  have h := Real.summable_log_one_add_of_summable (primeKernelMoment_summable 0 hs)
  apply h.congr
  intro p
  simp only [kernelPrimeLog,kernelPrimeFactor_eq_moment p.property]

/-- Product uniqueness identifies the actual Dirichlet series with the
exponential of the convergent local log series. -/
theorem kernelDirichlet_eq_exp_prime_logs {s : ℝ} (hs : -(1/4 : ℝ) ≤ s) :
    kernelDirichlet s = Real.exp (∑' p : Nat.Primes, kernelPrimeLog p s) :=
  (kernelPrimeFactor_hasProd (by linarith)).unique
    (Real.hasProd_of_hasSum_log (fun p : Nat.Primes => kernelPrimeFactor_pos p.property hs)
      (kernelPrimeLog_summable hs).hasSum)

theorem kernelDirichlet_pos_on_halfline {s : ℝ} (hs : -(1/4 : ℝ) ≤ s) :
    0 < kernelDirichlet s := by
  rw [kernelDirichlet_eq_exp_prime_logs hs]
  exact Real.exp_pos _

theorem kernelLogDirichlet_eq_prime_logs {s : ℝ} (hs : -(1/4 : ℝ) ≤ s) :
    kernelLogDirichlet s = ∑' p : Nat.Primes, kernelPrimeLog p s := by
  rw [kernelLogDirichlet,kernelDirichlet_eq_exp_prime_logs hs,Real.log_exp]

theorem primeLogSum_hasDerivAt {s : ℝ} (hs : -(1/4 : ℝ)<s) :
    HasDerivAt (fun t : ℝ => ∑' p : Nat.Primes, kernelPrimeLog p t)
      (∑' p : Nat.Primes, primeFactorLogSlope p s) s := by
  exact hasDerivAt_tsum_of_isPreconnected primeLogFirstMajorant_summable
    isOpen_Ioi (convex_Ioi (-(1/4 : ℝ))).isPreconnected
    (fun p t ht => kernelPrimeLog_hasDerivAt p.property ht.le)
    (fun p t ht => primeFactorLogSlope_norm_bound p.property ht.le)
    (show (0 : ℝ) ∈ Set.Ioi (-(1/4 : ℝ)) by norm_num)
    (kernelPrimeLog_summable (s:=0) (by norm_num)) hs

theorem kernelLogDirichlet_hasDerivAt_primeSeries {s : ℝ} (hs : -(1/4 : ℝ)<s) :
    HasDerivAt kernelLogDirichlet (∑' p : Nat.Primes, primeFactorLogSlope p s) s := by
  apply (primeLogSum_hasDerivAt hs).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with t ht
  exact kernelLogDirichlet_eq_prime_logs ht.le

theorem primeSlopeSum_hasDerivAt {s : ℝ} (hs : -(1/4 : ℝ)<s) :
    HasDerivAt (fun t : ℝ => ∑' p : Nat.Primes, primeFactorLogSlope p t)
      (∑' p : Nat.Primes, primeFactorLogSecond p s) s := by
  have h0 : Summable (fun p : Nat.Primes => primeFactorLogSlope p 0) := by
    have he : (fun p : Nat.Primes => primeFactorLogSlope p 0) =
        (fun p : Nat.Primes => primeLogSlope p) := funext (fun p => primeFactorLogSlope_zero p.property)
    rw [he]
    exact primeLogSlope_hasSum.summable
  exact hasDerivAt_tsum_of_isPreconnected primeLogSecondMajorant_summable
    isOpen_Ioi (convex_Ioi (-(1/4 : ℝ))).isPreconnected
    (fun p t ht => primeFactorLogSlope_hasDerivAt p.property ht.le)
    (fun p t ht => primeFactorLogSecond_norm_bound p ht.le)
    (show (0 : ℝ) ∈ Set.Ioi (-(1/4 : ℝ)) by norm_num) h0 hs

/-- The first explicit prime sum is the actual logarithmic derivative. -/
theorem kernelLogSlope_eq_manuscriptS1 : kernelLogSlope = manuscriptS1 := by
  rw [kernelLogSlope,(kernelLogDirichlet_hasDerivAt_primeSeries (s:=0) (by norm_num)).deriv]
  have he : (fun p : Nat.Primes => primeFactorLogSlope p 0) =
      (fun p : Nat.Primes => primeLogSlope p) := funext (fun p => primeFactorLogSlope_zero p.property)
  rw [he]
  exact primeLogSlope_hasSum.tsum_eq

/-- The second explicit prime sum is the actual second logarithmic derivative. -/
theorem kernelLogCurvature_eq_manuscriptS2 : kernelLogCurvature = manuscriptS2 := by
  have he : deriv kernelLogDirichlet =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => ∑' p : Nat.Primes, primeFactorLogSlope p t) := by
    filter_upwards [Ioi_mem_nhds (show -(1/4 : ℝ)<0 by norm_num)] with t ht
    exact (kernelLogDirichlet_hasDerivAt_primeSeries ht).deriv
  have h := (primeSlopeSum_hasDerivAt (s:=0) (by norm_num)).congr_of_eventuallyEq he
  rw [kernelLogCurvature,h.deriv]
  have hf : (fun p : Nat.Primes => primeFactorLogSecond p 0) =
      (fun p : Nat.Primes => primeLogCurvature p) := funext (fun p => primeFactorLogSecond_zero p.property)
  rw [hf]
  exact primeLogCurvature_hasSum.tsum_eq

theorem kernelMoment_one_prime_sum : kernelMoment 1 = -manuscriptS1*kernelMoment 0 := by
  rw [← kernelLogSlope_eq_manuscriptS1]
  exact kernelMoment_one_logSlope

theorem kernelMoment_two_prime_sums : kernelMoment 2 =
    (manuscriptS1^2+manuscriptS2)*kernelMoment 0 := by
  rw [← kernelLogSlope_eq_manuscriptS1,← kernelLogCurvature_eq_manuscriptS2]
  exact kernelMoment_two_logCurvature

/-- The exact manuscript polynomial, with its explicit convergent prime sums.
The gamma parameters remain arbitrary here; no numeric certificate is used. -/
theorem kernelLaurentPolynomial_prime_sums (γ₀ γ₁ t : ℝ) :
    kernelLaurentPolynomial (2*γ₀) (γ₀^2-2*γ₁) t = (1/(12*twinConstant))*
      (t^2+2*(manuscriptS1+2*γ₀)*t+(manuscriptS1+2*γ₀)^2+
        manuscriptS2-2*γ₀^2-4*γ₁) := by
  rw [← kernelLogSlope_eq_manuscriptS1,← kernelLogCurvature_eq_manuscriptS2]
  exact kernelLaurentPolynomial_stieltjes_form γ₀ γ₁ t

end TwinBrunSieve
