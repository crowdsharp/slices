import Subcubic.BT210ConvolutionArithmetic
import Subcubic.Wheel210Real
import BrunTitchmarsh.ConvolutionMeanValue
import BrunTitchmarsh.ConvolutionPrimeRemoval
import BrunTitchmarsh.PrimeProductRemoval
import BrunTitchmarsh.SquareLift
import BrunTitchmarsh.SquarefreeInclusionExclusion
import BrunTitchmarsh.SquarefreeMeanValue
import BrunTitchmarsh.SquarefreeMobius
import BrunTitchmarsh.UpsilonDensity
import BrunTitchmarsh.ZetaEulerProducts

/-! Pass93 compatibility names for the native Brun–Titchmarsh proofs. -/
namespace Subcubic.Wheel210.BT
open Finset
theorem reciprocal_power_eulerProduct {k : ℕ} (hk : 1 < k) :
    HasProd (fun p : Nat.Primes => (1 - 1 / (p : ℝ) ^ k)⁻¹)
      (∑' n : ℕ, 1 / (n : ℝ) ^ k) := by
  apply BrunTitchmarsh.reciprocal_power_eulerProduct <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset
theorem convolution_signed_factor_pos {p : ℕ} (hp : p.Prime) :
    0 < 1 + 2 / ((p : ℝ) ^ 2 - 1) := by
  apply BrunTitchmarsh.convolution_signed_factor_pos <;> assumption

theorem convolutionWeight_remove_primes {M : ℕ} (hM : M ≠ 0) :
    (∑' d : ℕ, convolutionWeight M d / d) *
      (∏ p ∈ M.primeFactors, (1 + 2 / ((p : ℝ) ^ 2 - 1))) =
        ∑' d : ℕ, convolutionWeight 1 d / d := by
  apply BrunTitchmarsh.convolutionWeight_remove_primes <;> assumption

theorem convolutionWeight_sum_eq_base_mul_factors {M : ℕ} (hM : M ≠ 0) :
    (∑' d : ℕ, convolutionWeight M d / d) =
      (∑' d : ℕ, convolutionWeight 1 d / d) *
        ∏ p ∈ M.primeFactors, (((p : ℝ) ^ 2 - 1) / ((p : ℝ) ^ 2 + 1)) := by
  apply BrunTitchmarsh.convolutionWeight_sum_eq_base_mul_factors <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset
theorem zeta_two_eulerProduct :
    HasProd (fun p : Nat.Primes => (1 - 1 / (p : ℝ) ^ 2)⁻¹) (Real.pi ^ 2 / 6) := by
  apply BrunTitchmarsh.zeta_two_eulerProduct <;> assumption

theorem zeta_four_eulerProduct :
    HasProd (fun p : Nat.Primes => (1 - 1 / (p : ℝ) ^ 4)⁻¹) (Real.pi ^ 4 / 90) := by
  apply BrunTitchmarsh.zeta_four_eulerProduct <;> assumption

theorem reciprocal_power_factor_eq {x : ℝ} (hx : x ≠ 0) (k : ℕ) :
    (1 - 1 / x ^ k)⁻¹ = x ^ k / (x ^ k - 1) := by
  apply BrunTitchmarsh.reciprocal_power_factor_eq <;> assumption

theorem convolution_signed_factor_zeta {p : ℕ} (hp : p.Prime) :
    (1 + 2 / ((p : ℝ) ^ 2 - 1)) * (1 - 1 / (p : ℝ) ^ 4)⁻¹ =
      (1 - 1 / (p : ℝ) ^ 2)⁻¹ * (1 - 1 / (p : ℝ) ^ 2)⁻¹ := by
  apply BrunTitchmarsh.convolution_signed_factor_zeta <;> assumption

theorem convolutionWeight_sum_one :
    (∑' d : ℕ, convolutionWeight 1 d / d) = (5 / 2 : ℝ) := by
  apply BrunTitchmarsh.convolutionWeight_sum_one <;> assumption

theorem convolutionWeight_sum_eq {M : ℕ} (hM : M ≠ 0) :
    (∑' d : ℕ, convolutionWeight M d / d) =
      (5 / 2 : ℝ) * ∏ p ∈ M.primeFactors,
        (((p : ℝ) ^ 2 - 1) / ((p : ℝ) ^ 2 + 1)) := by
  apply BrunTitchmarsh.convolutionWeight_sum_eq <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset
noncomputable alias squarefreeDensity := BrunTitchmarsh.squarefreeDensity
noncomputable alias upsilonDensity := BrunTitchmarsh.upsilonDensity
noncomputable alias convolutionHalfMass := BrunTitchmarsh.convolutionHalfMass
theorem squarefreeDensity_nonneg (M : ℕ) : 0 ≤ squarefreeDensity M := by
  apply BrunTitchmarsh.squarefreeDensity_nonneg <;> assumption

theorem density_eq_prime_product {M : ℕ} (hM : M ≠ 0) :
    density M = ∏ p ∈ M.primeFactors, (1 - 1 / (p : ℝ)) := by
  apply BrunTitchmarsh.density_eq_prime_product <;> assumption

theorem reciprocal_one_add_inv_eq {x : ℝ} (hx : x ≠ 0) :
    (1 + 1 / x)⁻¹ = x / (x + 1) := by
  apply BrunTitchmarsh.reciprocal_one_add_inv_eq <;> assumption

theorem squarefreeDensity_mul_convolutionMean {M : ℕ} (hM : M ≠ 0) :
    squarefreeDensity M * (∑' d : ℕ, convolutionWeight M d / d) = upsilonDensity M := by
  apply BrunTitchmarsh.squarefreeDensity_mul_convolutionMean <;> assumption

theorem convolutionHalfMass_hasProd (M : ℕ) :
    HasProd (fun p : Nat.Primes => if (p : ℕ).Coprime M then
      1 + 2 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) else 1) (convolutionHalfMass M) := by
  apply BrunTitchmarsh.convolutionHalfMass_hasProd <;> assumption

theorem convolutionHalfMass_ge_one (M : ℕ) : 1 ≤ convolutionHalfMass M := by
  apply BrunTitchmarsh.convolutionHalfMass_ge_one <;> assumption

theorem upsilonSum_error_bound_density {M : ℕ} (hM : M ≠ 0) {κ : ℝ}
    (hQ : ∀ X : ℝ, 1 ≤ X →
      |squarefreeCount M X - squarefreeDensity M * X| ≤ κ * Real.sqrt X)
    {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum M W - upsilonDensity M * W| ≤
      max κ (squarefreeDensity M) * Real.sqrt W * convolutionHalfMass M := by
  apply BrunTitchmarsh.upsilonSum_error_bound_density <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset ArithmeticFunction
theorem isSquare_mul_iff_of_coprime {m n : ℕ} (hc : m.Coprime n) :
    IsSquare (m * n) ↔ IsSquare m ∧ IsSquare n := by
  apply BrunTitchmarsh.isSquare_mul_iff_of_coprime <;> assumption

noncomputable alias squareLift := BrunTitchmarsh.squareLift
theorem squareLift_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    squareLift f n = if IsSquare n then f n.sqrt else 0 := by
  apply BrunTitchmarsh.squareLift_apply <;> assumption

theorem squareLift_sq (f : ArithmeticFunction ℝ) (n : ℕ) :
    squareLift f (n ^ 2) = f n := by
  apply BrunTitchmarsh.squareLift_sq <;> assumption

theorem squareLift_eq_zero {f : ArithmeticFunction ℝ} {n : ℕ} (hn : ¬IsSquare n) :
    squareLift f n = 0 := by
  apply BrunTitchmarsh.squareLift_eq_zero <;> assumption

theorem squareLift_multiplicative {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative) :
    (squareLift f).IsMultiplicative := by
  apply BrunTitchmarsh.squareLift_multiplicative <;> assumption

theorem coprimeRestriction_squareLift (M : ℕ) (f : ArithmeticFunction ℝ) :
    coprimeRestriction M (squareLift f) = squareLift (coprimeRestriction M f) := by
  apply BrunTitchmarsh.coprimeRestriction_squareLift <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset ArithmeticFunction
theorem squareLift_moebius_prime_pow {p k : ℕ} (hp : p.Prime) :
    squareLift (moebius : ArithmeticFunction ℝ) (p ^ (k + 1)) =
      if k = 1 then -1 else 0 := by
  apply BrunTitchmarsh.squareLift_moebius_prime_pow <;> assumption

theorem squareLift_moebius_convolution :
    squareLift (moebius : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ) =
      (moebius : ArithmeticFunction ℝ).pmul moebius := by
  apply BrunTitchmarsh.squareLift_moebius_convolution <;> assumption

theorem coprimeRestriction_convolution (M : ℕ) (f g : ArithmeticFunction ℝ) :
    coprimeRestriction M (f * g) = coprimeRestriction M f * coprimeRestriction M g := by
  apply BrunTitchmarsh.coprimeRestriction_convolution <;> assumption

noncomputable alias wheelKernel := BrunTitchmarsh.wheelKernel
noncomputable alias wheelMoebius := BrunTitchmarsh.wheelMoebius
theorem squarefreeKernel_moebius_convolution (M : ℕ) :
    squareLift (wheelMoebius M) * wheelKernel M = squarefreeKernel M := by
  apply BrunTitchmarsh.squarefreeKernel_moebius_convolution <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset ArithmeticFunction
theorem sum_squareLift (f : ArithmeticFunction ℝ) (g : ℕ → ℝ) (N : ℕ) :
    (∑ d ∈ Icc 1 N, squareLift f d * g d) =
      ∑ b ∈ Icc 1 N.sqrt, f b * g (b ^ 2) := by
  apply BrunTitchmarsh.sum_squareLift <;> assumption

theorem moebius_sq_sum_square_divisors (n : ℕ) :
    (moebius n : ℝ) ^ 2 =
      ∑ b ∈ Icc 1 n.sqrt, if b ^ 2 ∣ n then (moebius b : ℝ) else 0 := by
  apply BrunTitchmarsh.moebius_sq_sum_square_divisors <;> assumption

theorem wheelKernel_apply_pos (M : ℕ) {n : ℕ} (hn : n ≠ 0) :
    wheelKernel M n = if n.Coprime M then 1 else 0 := by
  apply BrunTitchmarsh.wheelKernel_apply_pos <;> assumption

theorem sum_wheelKernel (M N : ℕ) :
    (∑ n ∈ Icc 1 N, wheelKernel M n) = (prefixCount M N : ℝ) := by
  apply BrunTitchmarsh.sum_wheelKernel <;> assumption

theorem squarefreeCount_nat_inclusion_exclusion (M N : ℕ) :
    (sieveSupport M N).card = ∑ b ∈ (Icc 1 N.sqrt).filter (fun b => b.Coprime M),
      (moebius b : ℝ) * (prefixCount M (N / b ^ 2) : ℝ) := by
  apply BrunTitchmarsh.squarefreeCount_nat_inclusion_exclusion <;> assumption

theorem nat_sqrt_floor_eq_floor_sqrt {X : ℝ} (hX : 0 ≤ X) :
    Nat.sqrt ⌊X⌋₊ = ⌊Real.sqrt X⌋₊ := by
  apply BrunTitchmarsh.nat_sqrt_floor_eq_floor_sqrt <;> assumption

theorem squarefreeCount_inclusion_exclusion (M : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    squarefreeCount M X =
      ∑ b ∈ (Icc 1 ⌊Real.sqrt X⌋₊).filter (fun b => b.Coprime M),
        (moebius b : ℝ) * realCount M (X / (b : ℝ) ^ 2) := by
  apply BrunTitchmarsh.squarefreeCount_inclusion_exclusion <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset
theorem wheel_prime_product_restore {M : ℕ} (hM : M ≠ 0) {F : ℕ → ℝ} {a b : ℝ}
    (hpart : HasProd (fun p : Nat.Primes => if (p : ℕ).Coprime M then F p else 1) a)
    (hfull : HasProd (fun p : Nat.Primes => F p) b) :
    a * (∏ p ∈ M.primeFactors, F p) = b := by
  apply BrunTitchmarsh.wheel_prime_product_restore <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset ArithmeticFunction
theorem abs_wheelMoebius_le_one (M n : ℕ) : |wheelMoebius M n| ≤ 1 := by
  apply BrunTitchmarsh.abs_wheelMoebius_le_one <;> assumption

theorem wheelMoebius_one (M : ℕ) : wheelMoebius M 1 = 1 := by
  apply BrunTitchmarsh.wheelMoebius_one <;> assumption

theorem wheelMoebius_abs_div_sq_summable (M : ℕ) :
    Summable (fun d : ℕ => |wheelMoebius M d| / (d : ℝ) ^ 2) := by
  apply BrunTitchmarsh.wheelMoebius_abs_div_sq_summable <;> assumption

theorem wheelMoebius_div_sq_summable (M : ℕ) :
    Summable (fun d : ℕ => wheelMoebius M d / (d : ℝ) ^ 2) := by
  apply BrunTitchmarsh.wheelMoebius_div_sq_summable <;> assumption

theorem wheelMoebius_local_hasSum (M : ℕ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => wheelMoebius M (p ^ k) / ((p ^ k : ℕ) : ℝ) ^ 2)
      (if p.Coprime M then 1 - 1 / (p : ℝ) ^ 2 else 1) := by
  apply BrunTitchmarsh.wheelMoebius_local_hasSum <;> assumption

theorem wheelMoebius_eulerProduct (M : ℕ) :
    HasProd (fun p : Nat.Primes => if (p : ℕ).Coprime M then
      1 - 1 / (p : ℝ) ^ 2 else 1)
      (∑' d : ℕ, wheelMoebius M d / (d : ℝ) ^ 2) := by
  apply BrunTitchmarsh.wheelMoebius_eulerProduct <;> assumption

theorem wheelMoebius_sum_one :
    (∑' d : ℕ, wheelMoebius 1 d / (d : ℝ) ^ 2) = 6 / Real.pi ^ 2 := by
  apply BrunTitchmarsh.wheelMoebius_sum_one <;> assumption

theorem wheelMoebius_sum_eq {M : ℕ} (hM : M ≠ 0) :
    (∑' d : ℕ, wheelMoebius M d / (d : ℝ) ^ 2) =
      (6 / Real.pi ^ 2) * ∏ p ∈ M.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹ := by
  apply BrunTitchmarsh.wheelMoebius_sum_eq <;> assumption

theorem density_mul_wheelMoebius_sum {M : ℕ} (hM : M ≠ 0) :
    density M * (∑' d : ℕ, wheelMoebius M d / (d : ℝ) ^ 2) = squarefreeDensity M := by
  apply BrunTitchmarsh.density_mul_wheelMoebius_sum <;> assumption

end Subcubic.Wheel210.BT
