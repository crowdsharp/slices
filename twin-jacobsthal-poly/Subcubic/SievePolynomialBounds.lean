import Subcubic.ExtendedSieveForms

/-! Polynomial bounds for the inner sieve integral. The logarithm and
reciprocal inequalities are proved by derivatives and exact algebra. -/
namespace Subcubic
open Set

noncomputable def sieveLogLower (t : ℝ) : ℝ := t-t^2/2+t^3/3-t^4/4
noncomputable def sieveLogUpper (t : ℝ) : ℝ := t-t^2/2+t^3/3-t^4/4+t^5/5
noncomputable def sieveReciprocalLower (t : ℝ) : ℝ := 1/2-t/4+t^2/8-t^3/16
noncomputable def sieveReciprocalUpper (t : ℝ) : ℝ := 1/2-t/4+t^2/8-t^3/16+t^4/32

theorem sieveLogLower_hasDerivAt (t : ℝ) :
    HasDerivAt sieveLogLower (1-t+t^2-t^3) t := by
  convert (((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2)).add
    (((hasDerivAt_id t).pow 3).div_const 3)).sub (((hasDerivAt_id t).pow 4).div_const 4) using 1 <;>
    dsimp [sieveLogLower] <;> ring

theorem sieveLogUpper_hasDerivAt (t : ℝ) :
    HasDerivAt sieveLogUpper (1-t+t^2-t^3+t^4) t := by
  convert (sieveLogLower_hasDerivAt t).add (((hasDerivAt_id t).pow 5).div_const 5) using 1 <;>
    dsimp [sieveLogUpper,sieveLogLower] <;> ring

theorem sieveLogLower_error_derivative {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun x => Real.log (1+x)-sieveLogLower x) (t^4/(1+t)) t := by
  have hn : 1+t ≠ 0 := by linarith
  convert (((hasDerivAt_id t).const_add 1).log hn).sub (sieveLogLower_hasDerivAt t) using 1
  field_simp
  <;> ring

theorem sieveLogUpper_error_derivative {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun x => sieveLogUpper x-Real.log (1+x)) (t^5/(1+t)) t := by
  have hn : 1+t ≠ 0 := by linarith
  convert (sieveLogUpper_hasDerivAt t).sub (((hasDerivAt_id t).const_add 1).log hn) using 1
  field_simp
  <;> ring

theorem sieve_log_polynomial_bounds {t : ℝ} (ht : 0 ≤ t) :
    sieveLogLower t ≤ Real.log (1+t) ∧ Real.log (1+t) ≤ sieveLogUpper t := by
  have hlo : MonotoneOn (fun x => Real.log (1+x)-sieveLogLower x) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx => (sieveLogLower_error_derivative hx).continuousAt.continuousWithinAt)
      (fun x hx => (sieveLogLower_error_derivative (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    have hx0 : 0 ≤ x := interior_subset hx
    positivity
  have hhi : MonotoneOn (fun x => sieveLogUpper x-Real.log (1+x)) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx => (sieveLogUpper_error_derivative hx).continuousAt.continuousWithinAt)
      (fun x hx => (sieveLogUpper_error_derivative (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    have hx0 : 0 ≤ x := interior_subset hx
    positivity
  have hl := hlo (show (0 : ℝ) ∈ Ici 0 by simp) ht ht
  have hu := hhi (show (0 : ℝ) ∈ Ici 0 by simp) ht ht
  norm_num [sieveLogLower,sieveLogUpper] at hl hu ⊢
  exact ⟨by linarith only [hl],by linarith only [hu]⟩

theorem sieve_log_lower_nonneg {t : ℝ} (ht : t ∈ Icc 0 1) : 0 ≤ sieveLogLower t := by
  have h1 : 0 ≤ t*(1-t/2) := mul_nonneg ht.1 (by linarith [ht.2])
  have h2 : 0 ≤ t^3*(1/3-t/4) := mul_nonneg (pow_nonneg ht.1 _) (by linarith [ht.2])
  dsimp [sieveLogLower]
  nlinarith only [h1,h2]

theorem sieve_reciprocal_polynomial_bounds {t : ℝ} (ht : 0 ≤ t) :
    sieveReciprocalLower t ≤ 1/(2+t) ∧ 1/(2+t) ≤ sieveReciprocalUpper t := by
  have hd : 0 < 2+t := by linarith
  constructor
  · apply (le_div_iff₀ hd).mpr
    dsimp [sieveReciprocalLower]
    nlinarith only [pow_nonneg ht 4]
  · apply (div_le_iff₀ hd).mpr
    dsimp [sieveReciprocalUpper]
    nlinarith only [pow_nonneg ht 5]

theorem sieve_reciprocal_lower_nonneg {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 ≤ sieveReciprocalLower t := by
  have h : 0 ≤ (1/2-t/4)*(1+t^2/4) := mul_nonneg (by linarith [ht.2]) (by positivity)
  dsimp [sieveReciprocalLower]
  nlinarith only [h]

theorem sieve_integrand_polynomial_bounds {t : ℝ} (ht : t ∈ Icc 0 1) :
    sieveLogLower t*sieveReciprocalLower t ≤ sieveIntegrand (2+t) ∧
    sieveIntegrand (2+t) ≤ sieveLogUpper t*sieveReciprocalUpper t := by
  have hl := sieve_log_polynomial_bounds ht.1
  have hr := sieve_reciprocal_polynomial_bounds ht.1
  have hlog : 0 ≤ Real.log (1+t) := Real.log_nonneg (by linarith [ht.1])
  have hrec : 0 ≤ 1/(2+t) := one_div_nonneg.mpr (by linarith [ht.1])
  have hlo := mul_le_mul hl.1 hr.1 (sieve_reciprocal_lower_nonneg ht) hlog
  have hhi := mul_le_mul hl.2 hr.2 hrec (hlog.trans hl.2)
  simpa only [sieveIntegrand,show 2+t-1=1+t by ring,div_eq_mul_inv,mul_one,one_mul] using And.intro hlo hhi

end Subcubic
