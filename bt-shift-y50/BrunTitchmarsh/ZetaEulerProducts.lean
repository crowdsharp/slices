import BrunTitchmarsh.ConvolutionSummability

/-! Euler products for reciprocal natural powers, used to evaluate the signed
convolution series. No numerical approximations of zeta values are used.
-/
namespace BrunTitchmarsh
open Finset

theorem reciprocal_power_eulerProduct {k : ℕ} (hk : 1 < k) :
    HasProd (fun p : Nat.Primes => (1 - 1 / (p : ℝ) ^ k)⁻¹)
      (∑' n : ℕ, 1 / (n : ℝ) ^ k) := by
  let f : ℕ →*₀ ℝ :=
    { toFun := fun n => 1 / (n : ℝ) ^ k
      map_zero' := by simp [ne_of_gt (lt_trans Nat.zero_lt_one hk)]
      map_one' := by simp
      map_mul' := by intro m n; simp [Nat.cast_mul, mul_pow, mul_inv, mul_comm] }
  have hsum : Summable (fun n : ℕ => ‖f n‖) := by
    change Summable (fun n : ℕ => ‖1 / (n : ℝ) ^ k‖)
    have hn : ∀ n : ℕ, (0 : ℝ) ≤ 1 / (n : ℝ) ^ k := fun n => by positivity
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hn _)] using
      Real.summable_one_div_nat_pow.mpr hk
  exact EulerProduct.eulerProduct_completely_multiplicative_hasProd (f := f) hsum

end BrunTitchmarsh
