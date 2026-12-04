import BrunTitchmarsh.ZetaEulerProducts
import BrunTitchmarsh.ConvolutionPrimeRemoval
import Mathlib.NumberTheory.ZetaValues

/-! Exact evaluation of the signed convolution series using the verified
zeta(2) and zeta(4) values. This is an equality of convergent series, not a
numerical enclosure or an assumed special-function evaluation.
-/
namespace BrunTitchmarsh
open Finset

theorem zeta_two_eulerProduct :
    HasProd (fun p : Nat.Primes => (1 - 1 / (p : ℝ) ^ 2)⁻¹) (Real.pi ^ 2 / 6) := by
  simpa only [hasSum_zeta_two.tsum_eq] using reciprocal_power_eulerProduct (k := 2) (by norm_num)

theorem zeta_four_eulerProduct :
    HasProd (fun p : Nat.Primes => (1 - 1 / (p : ℝ) ^ 4)⁻¹) (Real.pi ^ 4 / 90) := by
  simpa only [hasSum_zeta_four.tsum_eq] using reciprocal_power_eulerProduct (k := 4) (by norm_num)

theorem reciprocal_power_factor_eq {x : ℝ} (hx : x ≠ 0) (k : ℕ) :
    (1 - 1 / x ^ k)⁻¹ = x ^ k / (x ^ k - 1) := by
  have heq : 1 - 1 / x ^ k = (x ^ k - 1) / x ^ k := by
    field_simp
  rw [heq, inv_div]

theorem convolution_signed_factor_zeta {p : ℕ} (hp : p.Prime) :
    (1 + 2 / ((p : ℝ) ^ 2 - 1)) * (1 - 1 / (p : ℝ) ^ 4)⁻¹ =
      (1 - 1 / (p : ℝ) ^ 2)⁻¹ * (1 - 1 / (p : ℝ) ^ 2)⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp2 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hp4 : (p : ℝ) ^ 4 - 1 ≠ 0 := by nlinarith [sq_nonneg ((p : ℝ) ^ 2 - 1)]
  rw [reciprocal_power_factor_eq hp0, reciprocal_power_factor_eq hp0]
  field_simp
  ring

/-- The unrestricted signed product is ζ(2)^2/ζ(4) = 5/2. -/
theorem convolutionWeight_sum_one :
    (∑' d : ℕ, convolutionWeight 1 d / d) = (5 / 2 : ℝ) := by
  have hbase := convolutionWeight_eulerProduct_unconditional 1
  have h := hbase.mul zeta_four_eulerProduct
  have hfun : (fun p : Nat.Primes =>
      (if (p : ℕ).Coprime 1 then 1 + 2 / ((p : ℝ) ^ 2 - 1) else 1) *
        (1 - 1 / (p : ℝ) ^ 4)⁻¹) =
      (fun p : Nat.Primes => (1 - 1 / (p : ℝ) ^ 2)⁻¹ * (1 - 1 / (p : ℝ) ^ 2)⁻¹) := by
    funext p
    rw [if_pos (Nat.coprime_one_right (p : ℕ))]
    exact convolution_signed_factor_zeta p.property
  rw [hfun] at h
  have hval := h.unique (zeta_two_eulerProduct.mul zeta_two_eulerProduct)
  have hpi : Real.pi ^ 4 / 90 ≠ 0 := by positivity
  apply (mul_right_cancel₀ hpi)
  rw [hval]
  ring

/-- Exact signed mean for every positive modulus, including all finite wheel removals. -/
theorem convolutionWeight_sum_eq {M : ℕ} (hM : M ≠ 0) :
    (∑' d : ℕ, convolutionWeight M d / d) =
      (5 / 2 : ℝ) * ∏ p ∈ M.primeFactors,
        (((p : ℝ) ^ 2 - 1) / ((p : ℝ) ^ 2 + 1)) := by
  rw [convolutionWeight_sum_eq_base_mul_factors hM, convolutionWeight_sum_one]

end BrunTitchmarsh
