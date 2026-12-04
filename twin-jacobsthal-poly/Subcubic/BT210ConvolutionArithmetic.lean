import Subcubic.BT210Support
import BrunTitchmarsh.ConvolutionEulerFactors
import BrunTitchmarsh.ConvolutionSummability
import BrunTitchmarsh.DirichletSummatory
import BrunTitchmarsh.MultiplicativeSummability
import BrunTitchmarsh.SquarefreeConvolution
import BrunTitchmarsh.UpsilonEnvelope

/-! Pass93 compatibility names for the native Brun–Titchmarsh proofs. -/
namespace Subcubic.Wheel210.BT
open Finset ArithmeticFunction
noncomputable alias coprimeRestriction := BrunTitchmarsh.coprimeRestriction
theorem coprimeRestriction_apply (M n : ℕ) (f : ArithmeticFunction ℝ) :
    coprimeRestriction M f n = if n.Coprime M then f n else 0 := by
  apply BrunTitchmarsh.coprimeRestriction_apply <;> assumption

theorem coprimeRestriction_multiplicative (M : ℕ) {f : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) : (coprimeRestriction M f).IsMultiplicative := by
  apply BrunTitchmarsh.coprimeRestriction_multiplicative <;> assumption

noncomputable alias squarefreeKernel := BrunTitchmarsh.squarefreeKernel
theorem squarefreeKernel_multiplicative (M : ℕ) :
    (squarefreeKernel M).IsMultiplicative := by
  apply BrunTitchmarsh.squarefreeKernel_multiplicative <;> assumption

theorem squarefreeKernel_apply (M n : ℕ) :
    squarefreeKernel M n = if Squarefree n ∧ n.Coprime M then 1 else 0 := by
  apply BrunTitchmarsh.squarefreeKernel_apply <;> assumption

noncomputable alias upsilonKernel := BrunTitchmarsh.upsilonKernel
theorem upsilonKernel_multiplicative (M : ℕ) :
    (upsilonKernel M).IsMultiplicative := by
  apply BrunTitchmarsh.upsilonKernel_multiplicative <;> assumption

noncomputable alias liouvilleSign := BrunTitchmarsh.liouvilleSign
theorem liouvilleSign_apply {n : ℕ} (hn : n ≠ 0) :
    liouvilleSign n = (-1 : ℝ) ^ cardFactors n := by
  apply BrunTitchmarsh.liouvilleSign_apply <;> assumption

theorem liouvilleSign_multiplicative : liouvilleSign.IsMultiplicative := by
  apply BrunTitchmarsh.liouvilleSign_multiplicative <;> assumption

noncomputable alias convolutionWeight := BrunTitchmarsh.convolutionWeight
theorem convolutionWeight_multiplicative (M : ℕ) :
    (convolutionWeight M).IsMultiplicative := by
  apply BrunTitchmarsh.convolutionWeight_multiplicative <;> assumption

theorem convolutionWeight_one (M : ℕ) : convolutionWeight M 1 = 1 := by
  apply BrunTitchmarsh.convolutionWeight_one <;> assumption

theorem convolutionWeight_eq_zero {M n : ℕ} (hn : ¬n.Coprime M) :
    convolutionWeight M n = 0 := by
  apply BrunTitchmarsh.convolutionWeight_eq_zero <;> assumption

theorem convolutionWeight_prime_pow (M : ℕ) {p k : ℕ} (hp : p.Prime) :
    convolutionWeight M (p ^ (k + 1)) =
      if p.Coprime M then (-1 : ℝ) ^ k * (2 / ((p : ℝ) - 1)) else 0 := by
  apply BrunTitchmarsh.convolutionWeight_prime_pow <;> assumption

theorem squarefreeKernel_one (M : ℕ) : squarefreeKernel M 1 = 1 := by
  apply BrunTitchmarsh.squarefreeKernel_one <;> assumption

theorem squarefreeKernel_prime_pow (M : ℕ) {p k : ℕ} (hp : p.Prime) :
    squarefreeKernel M (p ^ (k + 1)) =
      if k = 0 ∧ p.Coprime M then 1 else 0 := by
  apply BrunTitchmarsh.squarefreeKernel_prime_pow <;> assumption

theorem upsilonKernel_apply (M n : ℕ) :
    upsilonKernel M n = if Squarefree n ∧ n.Coprime M then
      ∏ p ∈ n.primeFactors, ((p : ℝ) + 1) / ((p : ℝ) - 1) else 0 := by
  apply BrunTitchmarsh.upsilonKernel_apply <;> assumption

theorem upsilonKernel_prime_pow (M : ℕ) {p k : ℕ} (hp : p.Prime) :
    upsilonKernel M (p ^ (k + 1)) =
      if k = 0 ∧ p.Coprime M then ((p : ℝ) + 1) / ((p : ℝ) - 1) else 0 := by
  apply BrunTitchmarsh.upsilonKernel_prime_pow <;> assumption

theorem squarefreeKernel_convolve_prime_pow (M : ℕ) (g : ArithmeticFunction ℝ)
    {p k : ℕ} (hp : p.Prime) :
    (squarefreeKernel M * g) (p ^ (k + 1)) =
      g (p ^ (k + 1)) + (if p.Coprime M then 1 else 0) * g (p ^ k) := by
  apply BrunTitchmarsh.squarefreeKernel_convolve_prime_pow <;> assumption

theorem squarefree_convolution (M : ℕ) :
    squarefreeKernel M * convolutionWeight M = upsilonKernel M := by
  apply BrunTitchmarsh.squarefree_convolution <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset ArithmeticFunction
theorem sum_dirichlet_convolution (f g : ArithmeticFunction ℝ) (W : ℕ) :
    (∑ n ∈ Icc 1 W, (f * g) n) =
      ∑ d ∈ Icc 1 W, f d * ∑ m ∈ Icc 1 (W / d), g m := by
  apply BrunTitchmarsh.sum_dirichlet_convolution <;> assumption

theorem sum_positive_eq_sum_range (f : ArithmeticFunction ℝ) (W : ℕ) :
    (∑ n ∈ Icc 1 W, f n) = ∑ n ∈ range (W + 1), f n := by
  apply BrunTitchmarsh.sum_positive_eq_sum_range <;> assumption

theorem sum_squarefreeKernel (M W : ℕ) :
    (∑ n ∈ Icc 1 W, squarefreeKernel M n) = (sieveSupport M W).card := by
  apply BrunTitchmarsh.sum_squarefreeKernel <;> assumption

theorem sum_upsilonKernel (M W : ℕ) :
    (∑ n ∈ Icc 1 W, upsilonKernel M n) = sieveUpsilon (sieveSupport M W) := by
  apply BrunTitchmarsh.sum_upsilonKernel <;> assumption

theorem sieveUpsilon_convolution (M W : ℕ) :
    sieveUpsilon (sieveSupport M W) =
      ∑ d ∈ Icc 1 W, convolutionWeight M d * (sieveSupport M (W / d)).card := by
  apply BrunTitchmarsh.sieveUpsilon_convolution <;> assumption

noncomputable alias squarefreeCount := BrunTitchmarsh.squarefreeCount
noncomputable alias upsilonSum := BrunTitchmarsh.upsilonSum
theorem upsilonSum_convolution (M : ℕ) (W : ℝ) :
    upsilonSum M W = ∑ d ∈ (Icc 1 ⌊W⌋₊).filter (fun d => d.Coprime M),
      convolutionWeight M d * squarefreeCount M (W / d) := by
  apply BrunTitchmarsh.upsilonSum_convolution <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset ArithmeticFunction
theorem squarefreeCount_eq_zero {M : ℕ} {X : ℝ} (hX : X < 1) :
    squarefreeCount M X = 0 := by
  apply BrunTitchmarsh.squarefreeCount_eq_zero <;> assumption

theorem squarefreeCount_error_all {M : ℕ} {A κ : ℝ} (hA : 0 ≤ A)
    (hQ : ∀ X : ℝ, 1 ≤ X → |squarefreeCount M X - A * X| ≤ κ * Real.sqrt X)
    {X : ℝ} (hX : 0 ≤ X) :
    |squarefreeCount M X - A * X| ≤ max κ A * Real.sqrt X := by
  apply BrunTitchmarsh.squarefreeCount_error_all <;> assumption

theorem summable_div_of_summable_div_sqrt (v : ℕ → ℝ)
    (hv : Summable (fun d : ℕ => |v d| / Real.sqrt d)) :
    Summable (fun d : ℕ => v d / d) := by
  apply BrunTitchmarsh.summable_div_of_summable_div_sqrt <;> assumption

theorem convolution_summand_eq_zero {M : ℕ} {W : ℝ} (hW : 0 ≤ W) {d : ℕ}
    (hd : d ∉ Icc 1 ⌊W⌋₊) :
    convolutionWeight M d * squarefreeCount M (W / d) = 0 := by
  apply BrunTitchmarsh.convolution_summand_eq_zero <;> assumption

theorem upsilonSum_eq_tsum (M : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    upsilonSum M W = ∑' d : ℕ, convolutionWeight M d * squarefreeCount M (W / d) := by
  apply BrunTitchmarsh.upsilonSum_eq_tsum <;> assumption

theorem upsilonSum_error_bound {M : ℕ} {A κ : ℝ} (hA : 0 ≤ A)
    (hQ : ∀ X : ℝ, 1 ≤ X → |squarefreeCount M X - A * X| ≤ κ * Real.sqrt X)
    (hv : Summable (fun d : ℕ => |convolutionWeight M d| / Real.sqrt d))
    {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum M W - A * W * (∑' d : ℕ, convolutionWeight M d / d)| ≤
      max κ A * Real.sqrt W * (∑' d : ℕ, |convolutionWeight M d| / Real.sqrt d) := by
  apply BrunTitchmarsh.upsilonSum_error_bound <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset ArithmeticFunction
theorem convolutionWeight_abs_prime_pow (M : ℕ) {p k : ℕ} (hp : p.Prime) :
    |convolutionWeight M (p ^ (k + 1))| =
      if p.Coprime M then 2 / ((p : ℝ) - 1) else 0 := by
  apply BrunTitchmarsh.convolutionWeight_abs_prime_pow <;> assumption

theorem convolutionWeight_hasSum_prime (M : ℕ) {p : ℕ} (hp : p.Prime)
    {r : ℝ} (hr : |r| < 1) :
    HasSum (fun k : ℕ => convolutionWeight M (p ^ k) * r ^ k)
      (if p.Coprime M then 1 + 2 * r / (((p : ℝ) - 1) * (1 + r)) else 1) := by
  apply BrunTitchmarsh.convolutionWeight_hasSum_prime <;> assumption

theorem convolutionWeight_abs_hasSum_prime (M : ℕ) {p : ℕ} (hp : p.Prime)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ => |convolutionWeight M (p ^ k)| * r ^ k)
      (if p.Coprime M then 1 + 2 * r / (((p : ℝ) - 1) * (1 - r)) else 1) := by
  apply BrunTitchmarsh.convolutionWeight_abs_hasSum_prime <;> assumption

theorem convolutionWeight_hasSum_div_prime (M : ℕ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => convolutionWeight M (p ^ k) / (p ^ k : ℕ))
      (if p.Coprime M then 1 + 2 / ((p : ℝ) ^ 2 - 1) else 1) := by
  apply BrunTitchmarsh.convolutionWeight_hasSum_div_prime <;> assumption

theorem sqrt_natCast_pow (p k : ℕ) :
    Real.sqrt (p ^ k : ℕ) = (Real.sqrt p) ^ k := by
  apply BrunTitchmarsh.sqrt_natCast_pow <;> assumption

theorem convolutionWeight_abs_hasSum_div_sqrt_prime (M : ℕ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => |convolutionWeight M (p ^ k)| / Real.sqrt (p ^ k : ℕ))
      (if p.Coprime M then 1 + 2 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) else 1) := by
  apply BrunTitchmarsh.convolutionWeight_abs_hasSum_div_sqrt_prime <;> assumption

theorem convolutionWeight_eulerProduct (M : ℕ)
    (hv : Summable (fun d : ℕ => |convolutionWeight M d| / Real.sqrt d)) :
    HasProd (fun p : Nat.Primes => if (p : ℕ).Coprime M then
      1 + 2 / ((p : ℝ) ^ 2 - 1) else 1)
      (∑' d : ℕ, convolutionWeight M d / d) := by
  apply BrunTitchmarsh.convolutionWeight_eulerProduct <;> assumption

theorem convolutionWeight_abs_eulerProduct (M : ℕ)
    (hv : Summable (fun d : ℕ => |convolutionWeight M d| / Real.sqrt d)) :
    HasProd (fun p : Nat.Primes => if (p : ℕ).Coprime M then
      1 + 2 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) else 1)
      (∑' d : ℕ, |convolutionWeight M d| / Real.sqrt d) := by
  apply BrunTitchmarsh.convolutionWeight_abs_eulerProduct <;> assumption

theorem upsilonSum_error_bound_euler {M : ℕ} {A κ : ℝ} (hA : 0 ≤ A)
    (hQ : ∀ X : ℝ, 1 ≤ X → |squarefreeCount M X - A * X| ≤ κ * Real.sqrt X)
    (hv : Summable (fun d : ℕ => |convolutionWeight M d| / Real.sqrt d))
    {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum M W - A * W * (∏' p : Nat.Primes,
      if (p : ℕ).Coprime M then 1 + 2 / ((p : ℝ) ^ 2 - 1) else 1)| ≤
      max κ A * Real.sqrt W * (∏' p : Nat.Primes, if (p : ℕ).Coprime M then
        1 + 2 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) else 1) := by
  apply BrunTitchmarsh.upsilonSum_error_bound_euler <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset
theorem sum_range_multiplicative_le_exp {f a g : ℕ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hf : ∀ n, 0 ≤ f n)
    (hmul : ∀ {m n}, m.Coprime n → f (m * n) = f m * f n)
    (ha : ∀ p, p.Prime → 0 ≤ a p)
    (hloc : ∀ p, p.Prime → HasSum (fun k : ℕ => f (p ^ k)) (1 + a p))
    (hg0 : ∀ n, 0 ≤ g n) (hg : Summable g)
    (hmajor : ∀ p, p.Prime → a p ≤ g p) (N : ℕ) :
    (∑ n ∈ range N, f n) ≤ Real.exp (∑' n, g n) := by
  apply BrunTitchmarsh.sum_range_multiplicative_le_exp <;> assumption

theorem summable_multiplicative_of_local_majorant {f a g : ℕ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hf : ∀ n, 0 ≤ f n)
    (hmul : ∀ {m n}, m.Coprime n → f (m * n) = f m * f n)
    (ha : ∀ p, p.Prime → 0 ≤ a p)
    (hloc : ∀ p, p.Prime → HasSum (fun k : ℕ => f (p ^ k)) (1 + a p))
    (hg0 : ∀ n, 0 ≤ g n) (hg : Summable g)
    (hmajor : ∀ p, p.Prime → a p ≤ g p) : Summable f := by
  apply BrunTitchmarsh.summable_multiplicative_of_local_majorant <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset ArithmeticFunction
theorem summable_inv_nat_mul_sqrt :
    Summable (fun n : ℕ => 16 / ((n : ℝ) * Real.sqrt n)) := by
  apply BrunTitchmarsh.summable_inv_nat_mul_sqrt <;> assumption

theorem convolution_local_factor_le {p : ℕ} (hp : p.Prime) :
    2 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) ≤
      16 / ((p : ℝ) * Real.sqrt p) := by
  apply BrunTitchmarsh.convolution_local_factor_le <;> assumption

theorem convolutionWeight_abs_summable (M : ℕ) :
    Summable (fun d : ℕ => |convolutionWeight M d| / Real.sqrt d) := by
  apply BrunTitchmarsh.convolutionWeight_abs_summable <;> assumption

theorem convolutionWeight_div_summable (M : ℕ) :
    Summable (fun d : ℕ => convolutionWeight M d / d) := by
  apply BrunTitchmarsh.convolutionWeight_div_summable <;> assumption

theorem convolutionWeight_abs_eulerProduct_unconditional (M : ℕ) :
    HasProd (fun p : Nat.Primes => if (p : ℕ).Coprime M then
      1 + 2 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) else 1)
      (∑' d : ℕ, |convolutionWeight M d| / Real.sqrt d) := by
  apply BrunTitchmarsh.convolutionWeight_abs_eulerProduct_unconditional <;> assumption

theorem convolutionWeight_eulerProduct_unconditional (M : ℕ) :
    HasProd (fun p : Nat.Primes => if (p : ℕ).Coprime M then
      1 + 2 / ((p : ℝ) ^ 2 - 1) else 1)
      (∑' d : ℕ, convolutionWeight M d / d) := by
  apply BrunTitchmarsh.convolutionWeight_eulerProduct_unconditional <;> assumption

theorem upsilonSum_error_bound_of_squarefree {M : ℕ} {A κ : ℝ} (hA : 0 ≤ A)
    (hQ : ∀ X : ℝ, 1 ≤ X → |squarefreeCount M X - A * X| ≤ κ * Real.sqrt X)
    {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum M W - A * W * (∑' d : ℕ, convolutionWeight M d / d)| ≤
      max κ A * Real.sqrt W * (∑' d : ℕ, |convolutionWeight M d| / Real.sqrt d) := by
  apply BrunTitchmarsh.upsilonSum_error_bound_of_squarefree <;> assumption

theorem upsilonSum_error_bound_euler_of_squarefree {M : ℕ} {A κ : ℝ} (hA : 0 ≤ A)
    (hQ : ∀ X : ℝ, 1 ≤ X → |squarefreeCount M X - A * X| ≤ κ * Real.sqrt X)
    {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum M W - A * W * (∏' p : Nat.Primes,
      if (p : ℕ).Coprime M then 1 + 2 / ((p : ℝ) ^ 2 - 1) else 1)| ≤
      max κ A * Real.sqrt W * (∏' p : Nat.Primes, if (p : ℕ).Coprime M then
        1 + 2 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) else 1) := by
  apply BrunTitchmarsh.upsilonSum_error_bound_euler_of_squarefree <;> assumption

end Subcubic.Wheel210.BT
