import BrunTitchmarsh.JConvolution
import BrunTitchmarsh.ConvolutionSummability
import BrunTitchmarsh.PrimeProductRemoval
import BrunTitchmarsh.UpsilonDensity

/-! Convergence and exact mean of the J-count convolution coefficient. -/
namespace BrunTitchmarsh
open Finset ArithmeticFunction

theorem jWeight_abs_le_convolutionWeight (M n : ℕ) :
    |jWeight M n| ≤ |convolutionWeight M n| := by
  by_cases hn : n = 0
  · simp [hn]
  rw [jWeight, convolutionWeight, coprimeRestriction_apply, coprimeRestriction_apply]
  split_ifs
  · rw [pmul_apply, pmul_apply, abs_mul, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [prodPrimeFactors_apply hn, prodPrimeFactors_apply hn, abs_prod, abs_prod]
    apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    intro p _
    rw [abs_div, abs_div]
    norm_num only [abs_neg, abs_one, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right (by norm_num) (abs_nonneg _)
  · rfl

theorem jWeight_abs_summable (M : ℕ) :
    Summable (fun d : ℕ => |jWeight M d| / Real.sqrt d) :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun d => div_le_div_of_nonneg_right (jWeight_abs_le_convolutionWeight M d)
      (Real.sqrt_nonneg _)) (convolutionWeight_abs_summable M)

theorem jWeight_div_summable (M : ℕ) : Summable (fun d : ℕ => jWeight M d / d) :=
  summable_div_of_summable_div_sqrt _ (jWeight_abs_summable M)

theorem jWeight_halfMass_le (M : ℕ) :
    (∑' d : ℕ, |jWeight M d| / Real.sqrt d) ≤ convolutionHalfMass M := by
  apply Summable.tsum_le_tsum
    (fun d => div_le_div_of_nonneg_right (jWeight_abs_le_convolutionWeight M d) (Real.sqrt_nonneg _))
    (jWeight_abs_summable M) (convolutionWeight_abs_summable M)

/-- Local signed series, including its convergence. -/
theorem jWeight_hasSum_prime (M : ℕ) {p : ℕ} (hp : p.Prime)
    {r : ℝ} (hr : |r| < 1) :
    HasSum (fun k : ℕ => jWeight M (p ^ k) * r ^ k)
      (if p.Coprime M then 1 + 1 * r / (((p : ℝ) - 1) * (1 + r)) else 1) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, pow_zero, jWeight_one, mul_one]
  by_cases hc : p.Coprime M
  · rw [if_pos hc]
    have h := (hasSum_geometric_of_abs_lt_one (r := -r) (by simpa using hr)).mul_left
      (1 * r / ((p : ℝ) - 1))
    convert h using 1
    · funext k
      rw [jWeight_prime_pow M hp, if_pos hc, pow_succ, ← neg_one_mul r, mul_pow]
      ring
    · simp only [div_eq_mul_inv, mul_inv_rev, sub_neg_eq_add]
      ring
  · rw [if_neg hc, sub_self]
    convert (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0) using 1
    funext k
    rw [jWeight_prime_pow M hp, if_neg hc, zero_mul]


theorem jWeight_hasSum_div_prime (M : ℕ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => jWeight M (p ^ k) / (p ^ k : ℕ))
      (if p.Coprime M then 1 + 1 / ((p : ℝ) ^ 2 - 1) else 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp1)
  have h := jWeight_hasSum_prime M hp (r := 1 / p)
    (by rw [abs_of_nonneg (by positivity)]; exact (div_lt_one (by positivity)).mpr hp1)
  convert h using 1
  · funext k
    simp [Nat.cast_pow, div_pow, div_eq_mul_inv]
  · split_ifs <;> try rfl
    have hp2 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have hp_sub : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp_add : 1 + 1 / (p : ℝ) ≠ 0 := by positivity
    field_simp [hp0, hp2, hp_sub, hp_add] <;> ring


/-- Signed Euler product with weighted convergence proved above. -/
theorem jWeight_eulerProduct (M : ℕ) :
    HasProd (fun p : Nat.Primes => if (p : ℕ).Coprime M then
      1 + 1 / ((p : ℝ) ^ 2 - 1) else 1)
      (∑' d : ℕ, jWeight M d / d) := by
  have hsum : Summable (fun d : ℕ => ‖jWeight M d / d‖) := by
    have h := summable_div_of_summable_div_sqrt (fun d => |jWeight M d|)
      (by simpa only [abs_abs] using jWeight_abs_summable M)
    simpa only [Real.norm_eq_abs, abs_div, Nat.abs_cast] using h
  have hmul : ∀ {m n : ℕ}, m.Coprime n →
      jWeight M (m * n) / (m * n : ℕ) =
        (jWeight M m / m) * (jWeight M n / n) := by
    intro m n hmn
    rw [(jWeight_multiplicative M).map_mul_of_coprime hmn, Nat.cast_mul,
      mul_div_mul_comm]
  have h := EulerProduct.eulerProduct_hasProd
    (f := fun d : ℕ => jWeight M d / d)
    (by simp [jWeight_one]) hmul hsum (by simp)
  convert h using 1
  funext p
  exact (jWeight_hasSum_div_prime M p.property).tsum_eq.symm


theorem jWeight_local_factor_zeta {p : ℕ} (hp : p.Prime) :
    1 + 1 / ((p : ℝ) ^ 2 - 1) = (1 - 1 / (p : ℝ) ^ 2)⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp2 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  rw [reciprocal_power_factor_eq hp0]
  field_simp <;> ring

theorem jWeight_sum_eq {M : ℕ} (hM : M ≠ 0) :
    (∑' d : ℕ, jWeight M d / d) = (Real.pi ^ 2 / 6) *
      ∏ p ∈ M.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
  have hfull : HasProd (fun p : Nat.Primes => 1 + 1 / ((p : ℝ) ^ 2 - 1)) (Real.pi ^ 2 / 6) := by
    convert zeta_two_eulerProduct using 1
    funext p
    exact jWeight_local_factor_zeta p.property
  have h := wheel_prime_product_restore (F := fun p : ℕ => 1 + 1 / ((p : ℝ) ^ 2 - 1))
    hM (jWeight_eulerProduct M) hfull
  have hprod : (∏ p ∈ M.primeFactors, (1 + 1 / ((p : ℝ) ^ 2 - 1))) ≠ 0 := by
    apply ne_of_gt
    apply prod_pos
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hden : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  have heq := (eq_div_iff hprod).mpr h
  rw [heq, div_eq_mul_inv, ← prod_inv_distrib]
  congr 1
  apply prod_congr rfl
  intro p hp
  rw [jWeight_local_factor_zeta (Nat.prime_of_mem_primeFactors hp), inv_inv]

theorem squarefreeDensity_mul_jMean {M : ℕ} (hM : M ≠ 0) :
    squarefreeDensity M * (∑' d : ℕ, jWeight M d / d) = density M := by
  rw [squarefreeDensity, jWeight_sum_eq hM, density_eq_prime_product hM]
  have hpi : Real.pi ^ 2 ≠ 0 := by positivity
  calc
    _ = ∏ p ∈ M.primeFactors, ((1 + 1 / (p : ℝ))⁻¹ * (1 - 1 / (p : ℝ) ^ 2)) := by
      rw [prod_mul_distrib]
      field_simp <;> ring
    _ = _ := by
      apply prod_congr rfl
      intro p hp
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      have hplus : (p : ℝ) + 1 ≠ 0 := by positivity
      rw [reciprocal_one_add_inv_eq hp0]
      field_simp <;> ring

end BrunTitchmarsh
