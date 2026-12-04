import TwinBrunSieve.KernelLaurent
import TwinBrunSieve.FiveRoughSummatory

namespace TwinBrunSieve
open scoped BigOperators

/-- The actual divisor error, with general linear and constant coefficients. -/
noncomputable def divisorLogError (b c x : ℝ) : ℝ :=
  (weightedDivisorSum x : ℝ)-divisorLogPolynomial b c (Real.log x)

noncomputable def kernelConvolutionError (b c u : ℝ) : ℝ :=
  ∑' n : ℕ, (fiveRoughKernel n : ℝ)*divisorLogError b c (u/(n : ℝ))

noncomputable def kernelAbsoluteMass (a : ℝ) : ℝ := ∑' n : ℕ, kernelAbsWeight a n

theorem kernelAbsoluteMass_nonneg (a : ℝ) : 0 ≤ kernelAbsoluteMass a :=
  tsum_nonneg (kernelAbsWeight_nonneg a)

/-- The exact error series converges before any quantitative error estimate. -/
theorem kernel_convolution_error_hasSum {u : ℝ} (hu : 0 < u) (b c : ℝ) :
    HasSum (fun n : ℕ => (fiveRoughKernel n : ℝ)*divisorLogError b c (u/(n : ℝ)))
      ((fiveRoughJ u : ℝ)-kernelLaurentPolynomial b c (Real.log u)) := by
  have h := (fiveRoughJ_hasSum hu.le).sub (kernel_log_div_polynomial_hasSum hu b c)
  simpa only [divisorLogError,mul_sub] using h

theorem kernel_convolution_error_abs_summable {u : ℝ} (hu : 0 < u) (b c : ℝ) :
    Summable (fun n : ℕ => |(fiveRoughKernel n : ℝ)*divisorLogError b c (u/(n : ℝ))|) :=
  (kernel_convolution_error_hasSum hu b c).summable.abs

/-- Unconditional polynomial/error identity for the actual five-rough J. -/
theorem fiveRoughJ_laurent_decomposition {u : ℝ} (hu : 0 < u) (b c : ℝ) :
    (fiveRoughJ u : ℝ) = kernelLaurentPolynomial b c (Real.log u)+
      kernelConvolutionError b c u := by
  have h := (kernel_convolution_error_hasSum hu b c).tsum_eq
  change kernelConvolutionError b c u = _ at h
  linarith

theorem rpow_quotient_negative {u : ℝ} (hu : 0 ≤ u) (n : ℕ) (a : ℝ) :
    (u/(n : ℝ))^(-a) = u^(-a)*(n : ℝ)^a := by
  rw [Real.div_rpow hu (Nat.cast_nonneg n),Real.rpow_neg (Nat.cast_nonneg n),div_inv_eq_mul]

/-- The n=0 term vanishes, so the error estimate is needed only at x>0. -/
theorem kernel_error_term_bound {E : ℝ → ℝ} {C a u : ℝ} (hu : 0 < u)
    (hE : ∀ x : ℝ, 0 < x → |E x| ≤ C*x^(-a)) (n : ℕ) :
    |(fiveRoughKernel n : ℝ)*E (u/(n : ℝ))| ≤
      (C*u^(-a))*kernelAbsWeight a n := by
  by_cases hn : n=0
  · subst n; simp [kernelAbsWeight_zero]
  · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [abs_mul]
    calc
      _ ≤ |(fiveRoughKernel n : ℝ)| * (C*(u/(n : ℝ))^(-a)) :=
        mul_le_mul_of_nonneg_left (hE _ (div_pos hu hnpos)) (abs_nonneg _)
      _ = _ := by rw [rpow_quotient_negative hu.le]; unfold kernelAbsWeight; ring

/-- Quantitative transfer for any external error function and a<1/2. -/
theorem kernel_error_abs_summable {E : ℝ → ℝ} {C a u : ℝ}
    (ha : a < 1/2) (hu : 0 < u)
    (hE : ∀ x : ℝ, 0 < x → |E x| ≤ C*x^(-a)) :
    Summable (fun n : ℕ => |(fiveRoughKernel n : ℝ)*E (u/(n : ℝ))|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (kernel_error_term_bound hu hE)
    ((kernelAbsWeight_summable ha).mul_left (C*u^(-a)))

theorem kernel_error_tsum_bound {E : ℝ → ℝ} {C a u : ℝ}
    (ha : a < 1/2) (hu : 0 < u)
    (hE : ∀ x : ℝ, 0 < x → |E x| ≤ C*x^(-a)) :
    |∑' n : ℕ, (fiveRoughKernel n : ℝ)*E (u/(n : ℝ))| ≤
      C*kernelAbsoluteMass a*u^(-a) := by
  have hs := kernel_error_abs_summable ha hu hE
  have hn : Summable (fun n : ℕ => ‖(fiveRoughKernel n : ℝ)*E (u/(n : ℝ))‖) := by
    simpa only [Real.norm_eq_abs] using hs
  calc
    _ ≤ ∑' n : ℕ, |(fiveRoughKernel n : ℝ)*E (u/(n : ℝ))| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, (C*u^(-a))*kernelAbsWeight a n :=
      hs.tsum_le_tsum (kernel_error_term_bound hu hE)
        ((kernelAbsWeight_summable ha).mul_left (C*u^(-a)))
    _ = _ := by rw [tsum_mul_left]; unfold kernelAbsoluteMass; ring

/-- Only the divisor error estimate remains a hypothesis here; the kernel,
convergence, infinite decomposition, and transfer are the actual proved ones. -/
theorem fiveRoughJ_laurent_bound {b c C a u : ℝ}
    (ha : a < 1/2) (hu : 0 < u)
    (hD : ∀ x : ℝ, 0 < x → |divisorLogError b c x| ≤ C*x^(-a)) :
    |(fiveRoughJ u : ℝ)-kernelLaurentPolynomial b c (Real.log u)| ≤
      C*kernelAbsoluteMass a*u^(-a) := by
  rw [fiveRoughJ_laurent_decomposition hu b c,add_sub_cancel_left]
  exact kernel_error_tsum_bound ha hu hD

/-- Specialization to the paper's exponent and proposed divisor constant.
The divisor error estimate is explicit, not assumed as a global fact. -/
theorem fiveRoughJ_two_fifths_bound {b c u : ℝ} (hu : 0 < u)
    (hD : ∀ x : ℝ, 0 < x →
      |divisorLogError b c x| ≤ (10503/10000)*x^(-(2/5 : ℝ))) :
    |(fiveRoughJ u : ℝ)-kernelLaurentPolynomial b c (Real.log u)| ≤
      (10503/10000)*kernelAbsoluteMass (2/5)*u^(-(2/5 : ℝ)) :=
  fiveRoughJ_laurent_bound (by norm_num) hu hD

/-- Exact rational arithmetic reveals the final decimal needs upward rounding. -/
theorem remainder_constant_exact_product :
    (10503/10000 : ℝ)*(3432865/10000) = 7211076219/20000000 := by norm_num

theorem remainder_constant_exceeds_printed_rounding :
    (3605538/10000 : ℝ) < (10503/10000)*(3432865/10000) := by norm_num

theorem remainder_constant_upper_rounding :
    (10503/10000 : ℝ)*(3432865/10000) ≤ 360553811/1000000 := by norm_num

/-- The corrected decimal consequence, conditional on the two outstanding
analytic/numerical inputs, and valid at every positive real cutoff. -/
theorem fiveRoughJ_certified_input_bound {b c u : ℝ} (hu : 0 < u)
    (hD : ∀ x : ℝ, 0 < x →
      |divisorLogError b c x| ≤ (10503/10000)*x^(-(2/5 : ℝ)))
    (hH : kernelAbsoluteMass (2/5) ≤ 3432865/10000) :
    |(fiveRoughJ u : ℝ)-kernelLaurentPolynomial b c (Real.log u)| ≤
      (360553811/1000000)*u^(-(2/5 : ℝ)) := by
  apply (fiveRoughJ_two_fifths_bound hu hD).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hu.le _)
  exact (mul_le_mul_of_nonneg_left hH (by norm_num : (0 : ℝ) ≤ 10503/10000)).trans
    remainder_constant_upper_rounding

end TwinBrunSieve
