import TwinBrunSieve.ModSix
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Tactic.NormNum.Prime

/-! The exact five-rough Dirichlet convolution. All coefficients are rational;
no Dirichlet-series convergence argument is used. -/
namespace TwinBrunSieve
open scoped BigOperators ArithmeticFunction
open ArithmeticFunction Finset

noncomputable def divideByN (f : ArithmeticFunction ℚ) : ArithmeticFunction ℚ :=
  f.pdiv (ArithmeticFunction.id : ArithmeticFunction ℚ)

theorem divideByN_apply (f : ArithmeticFunction ℚ) (n : ℕ) :
    divideByN f n = f n / (n : ℚ) := by simp [divideByN]

theorem divideByN_one : divideByN (1 : ArithmeticFunction ℚ) = 1 := by
  ext n
  by_cases hn : n=1
  · subst n; simp [divideByN_apply]
  · simp [divideByN_apply, ArithmeticFunction.one_apply_ne hn]

theorem divideByN_mul (f g : ArithmeticFunction ℚ) :
    divideByN (f*g) = divideByN f * divideByN g := by
  ext n
  simp only [divideByN_apply, ArithmeticFunction.mul_apply]
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have h := (Nat.mem_divisorsAntidiagonal.mp ha).1
  rw [← div_eq_mul_inv, div_mul_div_comm, ← Nat.cast_mul, h]

theorem divideByN_multiplicative {f : ArithmeticFunction ℚ} (hf : f.IsMultiplicative) :
    (divideByN f).IsMultiplicative :=
  hf.pdiv ArithmeticFunction.isMultiplicative_id.natCast

noncomputable def divisorOverN : ArithmeticFunction ℚ :=
  divideByN (ArithmeticFunction.sigma 0 : ArithmeticFunction ℚ)

noncomputable def mobiusOverN : ArithmeticFunction ℚ :=
  divideByN (ArithmeticFunction.moebius : ArithmeticFunction ℚ)

theorem divisorOverN_apply (n : ℕ) :
    divisorOverN n = (n.divisors.card : ℚ)/(n : ℚ) := by
  simp [divisorOverN, divideByN_apply, ArithmeticFunction.sigma_zero_apply]

theorem mobiusOverN_apply (n : ℕ) :
    mobiusOverN n = (ArithmeticFunction.moebius n : ℚ)/(n : ℚ) := by
  simp [mobiusOverN, divideByN_apply]

theorem divisorOverN_factorization :
    divisorOverN = divideByN (ArithmeticFunction.zeta : ArithmeticFunction ℚ) *
      divideByN (ArithmeticFunction.zeta : ArithmeticFunction ℚ) := by
  rw [← divideByN_mul]
  unfold divisorOverN
  congr 1
  rw [← ArithmeticFunction.natCoe_mul]
  have h : ArithmeticFunction.zeta * ArithmeticFunction.zeta = ArithmeticFunction.sigma 0 := by
    simpa only [ArithmeticFunction.pow_zero_eq_zeta] using
      (ArithmeticFunction.zeta_mul_pow_eq_sigma (k := 0))
  rw [h]

theorem mobiusOverN_inverse :
    mobiusOverN * divideByN (ArithmeticFunction.zeta : ArithmeticFunction ℚ) = 1 := by
  rw [mobiusOverN, ← divideByN_mul, ArithmeticFunction.coe_moebius_mul_coe_zeta,
    divideByN_one]

noncomputable def sieveLocal (p : ℕ) : ℚ :=
  if p=2 ∨ p=3 then 0 else 2/((p : ℚ)-2)

noncomputable def fiveRoughSieve : ArithmeticFunction ℚ :=
  ((ArithmeticFunction.moebius : ArithmeticFunction ℚ).ppow 2).pmul
    (ArithmeticFunction.prodPrimeFactors sieveLocal)

noncomputable def fiveRoughKernel : ArithmeticFunction ℚ :=
  fiveRoughSieve * (mobiusOverN * mobiusOverN)

theorem fiveRoughSieve_multiplicative : fiveRoughSieve.IsMultiplicative :=
  (ArithmeticFunction.isMultiplicative_moebius.intCast.ppow).pmul
    (ArithmeticFunction.IsMultiplicative.prodPrimeFactors sieveLocal)

theorem fiveRoughKernel_multiplicative : fiveRoughKernel.IsMultiplicative :=
  fiveRoughSieve_multiplicative.mul
    ((divideByN_multiplicative ArithmeticFunction.isMultiplicative_moebius.intCast).mul
      (divideByN_multiplicative ArithmeticFunction.isMultiplicative_moebius.intCast))

/-- The exact global convolution identity, before taking summatory functions. -/
theorem fiveRough_convolution : fiveRoughKernel * divisorOverN = fiveRoughSieve := by
  rw [fiveRoughKernel, divisorOverN_factorization]
  calc
    fiveRoughSieve * (mobiusOverN * mobiusOverN) *
        (divideByN (ArithmeticFunction.zeta : ArithmeticFunction ℚ) *
        divideByN (ArithmeticFunction.zeta : ArithmeticFunction ℚ)) =
      fiveRoughSieve * (mobiusOverN * divideByN (ArithmeticFunction.zeta : ArithmeticFunction ℚ)) *
        (mobiusOverN * divideByN (ArithmeticFunction.zeta : ArithmeticFunction ℚ)) := by ring
    _ = fiveRoughSieve := by rw [mobiusOverN_inverse]; simp

theorem fiveRoughSieve_divisor_convolution (n : ℕ) :
    fiveRoughSieve n = ∑ a ∈ n.divisorsAntidiagonal,
      fiveRoughKernel a.1 * ((a.2.divisors.card : ℚ)/(a.2 : ℚ)) := by
  rw [← fiveRough_convolution, ArithmeticFunction.mul_apply]
  simp only [divisorOverN_apply]

end TwinBrunSieve
