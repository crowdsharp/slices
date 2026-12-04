import BrunTitchmarsh.ConvolutionMeanValue
import BrunTitchmarsh.RealDiscrepancy

/-! Exact identification of the manuscript's leading constant A_Υ.
The squarefree-count envelope is the remaining input to the final bound here.
-/
namespace BrunTitchmarsh
open Finset

noncomputable def squarefreeDensity (M : ℕ) : ℝ :=
  6 / Real.pi ^ 2 * ∏ p ∈ M.primeFactors, (1 + 1 / (p : ℝ))⁻¹

noncomputable def upsilonDensity (M : ℕ) : ℝ :=
  density M * 15 / Real.pi ^ 2 * ∏ p ∈ M.primeFactors, (1 + 1 / (p : ℝ) ^ 2)⁻¹

noncomputable def convolutionHalfMass (M : ℕ) : ℝ :=
  ∑' d : ℕ, |convolutionWeight M d| / Real.sqrt d

theorem squarefreeDensity_nonneg (M : ℕ) : 0 ≤ squarefreeDensity M := by
  unfold squarefreeDensity
  positivity

theorem density_eq_prime_product {M : ℕ} (hM : M ≠ 0) :
    density M = ∏ p ∈ M.primeFactors, (1 - 1 / (p : ℝ)) := by
  have ht : (M.totient : ℝ) = M * ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors M)
    push_cast at h
    exact h
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  rw [density_eq_totient, ht]
  simp only [one_div]
  field_simp

theorem reciprocal_one_add_inv_eq {x : ℝ} (hx : x ≠ 0) :
    (1 + 1 / x)⁻¹ = x / (x + 1) := by
  have heq : 1 + 1 / x = (x + 1) / x := by field_simp
  rw [heq, inv_div]

/-- A_sqf times the signed convolution series is exactly the stated A_Υ. -/
theorem squarefreeDensity_mul_convolutionMean {M : ℕ} (hM : M ≠ 0) :
    squarefreeDensity M * (∑' d : ℕ, convolutionWeight M d / d) = upsilonDensity M := by
  rw [squarefreeDensity, upsilonDensity, convolutionWeight_sum_eq hM,
    density_eq_prime_product hM]
  calc
    _ = (15 / Real.pi ^ 2) * ∏ p ∈ M.primeFactors,
        ((1 + 1 / (p : ℝ))⁻¹ * (((p : ℝ) ^ 2 - 1) / ((p : ℝ) ^ 2 + 1))) := by
      rw [prod_mul_distrib]
      ring
    _ = (15 / Real.pi ^ 2) * ∏ p ∈ M.primeFactors,
        ((1 - 1 / (p : ℝ)) * (1 + 1 / (p : ℝ) ^ 2)⁻¹) := by
      congr 1
      apply prod_congr rfl
      intro p hp
      have hp0 : (p : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      have hpplus : (p : ℝ) + 1 ≠ 0 := by positivity
      have hpplus2 : (p : ℝ) ^ 2 + 1 ≠ 0 := by positivity
      rw [reciprocal_one_add_inv_eq hp0, reciprocal_one_add_inv_eq (pow_ne_zero _ hp0)]
      field_simp
      ring
    _ = _ := by
      rw [prod_mul_distrib]
      ring

/-- The manuscript's V_(1/2) is a convergent Euler product with this real value. -/
theorem convolutionHalfMass_hasProd (M : ℕ) :
    HasProd (fun p : Nat.Primes => if (p : ℕ).Coprime M then
      1 + 2 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) else 1) (convolutionHalfMass M) :=
  convolutionWeight_abs_eulerProduct_unconditional M

theorem convolutionHalfMass_ge_one (M : ℕ) : 1 ≤ convolutionHalfMass M := by
  have h := (convolutionWeight_abs_summable M).le_tsum 1 (fun d _ => by positivity)
  simpa [convolutionHalfMass, convolutionWeight_one] using h

/-- Proposition 4.4's envelope with the exact leading coefficient and no
summability or Euler-product evaluation assumptions. Only the squarefree-count
estimate is supplied; its numerical constant is not certified by this theorem. -/
theorem upsilonSum_error_bound_density {M : ℕ} (hM : M ≠ 0) {κ : ℝ}
    (hQ : ∀ X : ℝ, 1 ≤ X →
      |squarefreeCount M X - squarefreeDensity M * X| ≤ κ * Real.sqrt X)
    {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum M W - upsilonDensity M * W| ≤
      max κ (squarefreeDensity M) * Real.sqrt W * convolutionHalfMass M := by
  have h := upsilonSum_error_bound_of_squarefree (squarefreeDensity_nonneg M) hQ hW
  have hmean : squarefreeDensity M * W * (∑' d : ℕ, convolutionWeight M d / d) =
      upsilonDensity M * W := by
    rw [← squarefreeDensity_mul_convolutionMean hM]
    ring
  rw [hmean] at h
  exact h

end BrunTitchmarsh
