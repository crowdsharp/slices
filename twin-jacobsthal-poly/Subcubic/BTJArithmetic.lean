import Subcubic.BTJSupport
import Subcubic.BT210ConvolutionEnvelope
import BrunTitchmarsh.JArithmetic
import BrunTitchmarsh.JConvolution
import BrunTitchmarsh.JCountEnvelope
import BrunTitchmarsh.JHalfMassRefinement
import BrunTitchmarsh.JWeightAnalysis
import BrunTitchmarsh.RefinedJCountBounds

/-! Pass93 compatibility names for the native Brun–Titchmarsh proofs. -/
namespace Subcubic.Wheel210.BT
open Finset ArithmeticFunction
noncomputable alias jNumeratorKernel := BrunTitchmarsh.jNumeratorKernel
theorem jNumeratorKernel_multiplicative (M : ℕ) :
    (jNumeratorKernel M).IsMultiplicative := by
  apply BrunTitchmarsh.jNumeratorKernel_multiplicative <;> assumption

noncomputable alias jWeight := BrunTitchmarsh.jWeight
theorem jWeight_multiplicative (M : ℕ) :
    (jWeight M).IsMultiplicative := by
  apply BrunTitchmarsh.jWeight_multiplicative <;> assumption

theorem jWeight_one (M : ℕ) : jWeight M 1 = 1 := by
  apply BrunTitchmarsh.jWeight_one <;> assumption

theorem jWeight_eq_zero {M n : ℕ} (hn : ¬n.Coprime M) :
    jWeight M n = 0 := by
  apply BrunTitchmarsh.jWeight_eq_zero <;> assumption

theorem jWeight_prime_pow (M : ℕ) {p k : ℕ} (hp : p.Prime) :
    jWeight M (p ^ (k + 1)) =
      if p.Coprime M then (-1 : ℝ) ^ k * (1 / ((p : ℝ) - 1)) else 0 := by
  apply BrunTitchmarsh.jWeight_prime_pow <;> assumption

theorem jNumeratorKernel_apply (M n : ℕ) :
    jNumeratorKernel M n = if Squarefree n ∧ n.Coprime M then
      ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) else 0 := by
  apply BrunTitchmarsh.jNumeratorKernel_apply <;> assumption

theorem jNumeratorKernel_prime_pow (M : ℕ) {p k : ℕ} (hp : p.Prime) :
    jNumeratorKernel M (p ^ (k + 1)) =
      if k = 0 ∧ p.Coprime M then (p : ℝ) / ((p : ℝ) - 1) else 0 := by
  apply BrunTitchmarsh.jNumeratorKernel_prime_pow <;> assumption

theorem jNumerator_convolution (M : ℕ) :
    squarefreeKernel M * jWeight M = jNumeratorKernel M := by
  apply BrunTitchmarsh.jNumerator_convolution <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset ArithmeticFunction
theorem prod_prime_ratio_eq_div_totient {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, (p : ℝ) / (p - 1)) = (n : ℝ) / n.totient := by
  apply BrunTitchmarsh.prod_prime_ratio_eq_div_totient <;> assumption

theorem jNumeratorKernel_totient (M n : ℕ) :
    jNumeratorKernel M n = if Squarefree n ∧ n.Coprime M then (n : ℝ) / n.totient else 0 := by
  apply BrunTitchmarsh.jNumeratorKernel_totient <;> assumption

theorem jNumeratorKernel_div (M n : ℕ) :
    jNumeratorKernel M n / (n : ℝ) =
      if Squarefree n ∧ n.Coprime M then 1 / (n.totient : ℝ) else 0 := by
  apply BrunTitchmarsh.jNumeratorKernel_div <;> assumption

theorem selbergJ_eq_jNumerator_sum (M N : ℕ) :
    selbergJ (sieveSupport M N) = ∑ n ∈ Icc 1 N, jNumeratorKernel M n / (n : ℝ) := by
  apply BrunTitchmarsh.selbergJ_eq_jNumerator_sum <;> assumption

noncomputable alias jSum := BrunTitchmarsh.jSum
noncomputable alias jCount := BrunTitchmarsh.jCount
theorem jSum_eq_sum (M : ℕ) (W : ℝ) :
    jSum M W = ∑ n ∈ Icc 1 ⌊W⌋₊, jNumeratorKernel M n / (n : ℝ) := by
  apply BrunTitchmarsh.jSum_eq_sum <;> assumption

theorem jCount_eq_support_sum (M : ℕ) (W : ℝ) :
    jCount M W = ∑ n ∈ sieveSupport M ⌊W⌋₊, (n : ℝ) / n.totient := by
  apply BrunTitchmarsh.jCount_eq_support_sum <;> assumption

theorem jCount_nat (M N : ℕ) :
    jCount M (N : ℝ) = ∑ n ∈ range (N + 1), jNumeratorKernel M n := by
  apply BrunTitchmarsh.jCount_nat <;> assumption

theorem jCount_nat_zero (M : ℕ) : jCount M 0 = 0 := by
  apply BrunTitchmarsh.jCount_nat_zero <;> assumption

theorem jCount_nat_succ (M N : ℕ) :
    jCount M ((N + 1 : ℕ) : ℝ) = jCount M (N : ℝ) + jNumeratorKernel M (N + 1) := by
  apply BrunTitchmarsh.jCount_nat_succ <;> assumption

theorem jSum_nat_succ (M N : ℕ) :
    jSum M ((N + 1 : ℕ) : ℝ) = jSum M (N : ℝ) + jNumeratorKernel M (N + 1) / (N + 1 : ℕ) := by
  apply BrunTitchmarsh.jSum_nat_succ <;> assumption

theorem jCount_convolution (M : ℕ) (W : ℝ) :
    jCount M W = ∑ d ∈ Icc 1 ⌊W⌋₊, jWeight M d * squarefreeCount M (W / d) := by
  apply BrunTitchmarsh.jCount_convolution <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset ArithmeticFunction
theorem jWeight_abs_le_convolutionWeight (M n : ℕ) :
    |jWeight M n| ≤ |convolutionWeight M n| := by
  apply BrunTitchmarsh.jWeight_abs_le_convolutionWeight <;> assumption

theorem jWeight_abs_summable (M : ℕ) :
    Summable (fun d : ℕ => |jWeight M d| / Real.sqrt d) := by
  apply BrunTitchmarsh.jWeight_abs_summable <;> assumption

theorem jWeight_div_summable (M : ℕ) : Summable (fun d : ℕ => jWeight M d / d) := by
  apply BrunTitchmarsh.jWeight_div_summable <;> assumption

theorem jWeight_halfMass_le (M : ℕ) :
    (∑' d : ℕ, |jWeight M d| / Real.sqrt d) ≤ convolutionHalfMass M := by
  apply BrunTitchmarsh.jWeight_halfMass_le <;> assumption

theorem jWeight_hasSum_prime (M : ℕ) {p : ℕ} (hp : p.Prime)
    {r : ℝ} (hr : |r| < 1) :
    HasSum (fun k : ℕ => jWeight M (p ^ k) * r ^ k)
      (if p.Coprime M then 1 + 1 * r / (((p : ℝ) - 1) * (1 + r)) else 1) := by
  apply BrunTitchmarsh.jWeight_hasSum_prime <;> assumption

theorem jWeight_hasSum_div_prime (M : ℕ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => jWeight M (p ^ k) / (p ^ k : ℕ))
      (if p.Coprime M then 1 + 1 / ((p : ℝ) ^ 2 - 1) else 1) := by
  apply BrunTitchmarsh.jWeight_hasSum_div_prime <;> assumption

theorem jWeight_eulerProduct (M : ℕ) :
    HasProd (fun p : Nat.Primes => if (p : ℕ).Coprime M then
      1 + 1 / ((p : ℝ) ^ 2 - 1) else 1)
      (∑' d : ℕ, jWeight M d / d) := by
  apply BrunTitchmarsh.jWeight_eulerProduct <;> assumption

theorem jWeight_local_factor_zeta {p : ℕ} (hp : p.Prime) :
    1 + 1 / ((p : ℝ) ^ 2 - 1) = (1 - 1 / (p : ℝ) ^ 2)⁻¹ := by
  apply BrunTitchmarsh.jWeight_local_factor_zeta <;> assumption

theorem jWeight_sum_eq {M : ℕ} (hM : M ≠ 0) :
    (∑' d : ℕ, jWeight M d / d) = (Real.pi ^ 2 / 6) *
      ∏ p ∈ M.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
  apply BrunTitchmarsh.jWeight_sum_eq <;> assumption

theorem squarefreeDensity_mul_jMean {M : ℕ} (hM : M ≠ 0) :
    squarefreeDensity M * (∑' d : ℕ, jWeight M d / d) = density M := by
  apply BrunTitchmarsh.squarefreeDensity_mul_jMean <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset ArithmeticFunction
theorem jConvolution_summand_eq_zero {M : ℕ} {W : ℝ} (hW : 0 ≤ W) {d : ℕ}
    (hd : d ∉ Icc 1 ⌊W⌋₊) :
    jWeight M d * squarefreeCount M (W / d) = 0 := by
  apply BrunTitchmarsh.jConvolution_summand_eq_zero <;> assumption

theorem jCount_eq_tsum (M : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    jCount M W = ∑' d : ℕ, jWeight M d * squarefreeCount M (W / d) := by
  apply BrunTitchmarsh.jCount_eq_tsum <;> assumption

theorem jCount_error_bound {M : ℕ} {A κ : ℝ} (hA : 0 ≤ A)
    (hQ : ∀ X : ℝ, 1 ≤ X → |squarefreeCount M X - A * X| ≤ κ * Real.sqrt X)
    (hv : Summable (fun d : ℕ => |jWeight M d| / Real.sqrt d))
    {W : ℝ} (hW : 0 ≤ W) :
    |jCount M W - A * W * (∑' d : ℕ, jWeight M d / d)| ≤
      max κ A * Real.sqrt W * (∑' d : ℕ, |jWeight M d| / Real.sqrt d) := by
  apply BrunTitchmarsh.jCount_error_bound <;> assumption

theorem jCount_error_density {M : ℕ} (hM : M ≠ 0) {κ : ℝ}
    (hQ : ∀ X : ℝ, 1 ≤ X → |squarefreeCount M X - squarefreeDensity M * X| ≤ κ * Real.sqrt X)
    {X : ℝ} (hX : 0 ≤ X) :
    |jCount M X - density M * X| ≤
      max κ (squarefreeDensity M) * Real.sqrt X * convolutionHalfMass M := by
  apply BrunTitchmarsh.jCount_error_density <;> assumption

theorem jCount_210_error {X : ℝ} (hX : 0 ≤ X) :
    |jCount 210 X - (8 / 35 : ℝ) * X| ≤ (11949 / 10000 : ℝ) * Real.sqrt X := by
  apply BrunTitchmarsh.jCount_210_error <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset ArithmeticFunction
theorem convolutionWeight_eq_pow_two_mul_jWeight (M n : ℕ) :
    convolutionWeight M n = (2 : ℝ)^n.primeFactors.card * jWeight M n := by
  apply BrunTitchmarsh.convolutionWeight_eq_pow_two_mul_jWeight <;> assumption

theorem two_mul_jWeight_abs_le {M n : ℕ} (hn : n ≠ 1) :
    2*|jWeight M n| ≤ |convolutionWeight M n| := by
  apply BrunTitchmarsh.two_mul_jWeight_abs_le <;> assumption

theorem jWeight_halfMass_refined (M : ℕ) :
    (∑' d : ℕ, |jWeight M d|/Real.sqrt d) ≤ (convolutionHalfMass M+1)/2 := by
  apply BrunTitchmarsh.jWeight_halfMass_refined <;> assumption

theorem jCount_error_density_refined {M : ℕ} (hM : M ≠ 0) {κ : ℝ}
    (hQ : ∀ X : ℝ, 1 ≤ X → |squarefreeCount M X-squarefreeDensity M*X| ≤ κ*Real.sqrt X)
    {X : ℝ} (hX : 0 ≤ X) :
    |jCount M X-density M*X| ≤
      max κ (squarefreeDensity M)*Real.sqrt X*((convolutionHalfMass M+1)/2) := by
  apply BrunTitchmarsh.jCount_error_density_refined <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset ArithmeticFunction
theorem jCount_refined_error_of_bounds {M : ℕ} (hM : M ≠ 0) {a V K : ℝ}
    (ha : a ≤ squarefreeDensity M)
    (hA : squarefreeDensity M ≤ 1/2)
    (hV : convolutionHalfMass M ≤ V)
    (hQ : ∀ X : ℝ, 1 ≤ X →
      |squarefreeCount M X-squarefreeDensity M*X| ≤ (1-squarefreeDensity M)*Real.sqrt X)
    (hK : (1-a)*((V+1)/2) ≤ K) {X : ℝ} (hX : 0 ≤ X) :
    |jCount M X-density M*X| ≤ K*Real.sqrt X := by
  apply BrunTitchmarsh.jCount_refined_error_of_bounds <;> assumption

theorem jCount_210_refined_error {X : ℝ} (hX : 0 ≤ X) :
    |jCount 210 X-density 210*X| ≤ (98661/100000 : ℝ)*Real.sqrt X := by
  apply BrunTitchmarsh.jCount_210_refined_error <;> assumption

end Subcubic.Wheel210.BT
