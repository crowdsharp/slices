import BrunTitchmarsh.SquarefreeConvolution

/-! The weighted-count convolution underlying the Selberg J sum. -/
namespace BrunTitchmarsh
open Finset ArithmeticFunction

noncomputable def jNumeratorKernel (M : ℕ) : ArithmeticFunction ℝ :=
  (squarefreeKernel M).pmul (prodPrimeFactors (fun p => (p : ℝ) / (p - 1)))

theorem jNumeratorKernel_multiplicative (M : ℕ) :
    (jNumeratorKernel M).IsMultiplicative :=
  (squarefreeKernel_multiplicative M).pmul (IsMultiplicative.prodPrimeFactors _)


/-- The J-count coefficient: alternating prime powers with amplitude 1/(p−1). -/
noncomputable def jWeight (M : ℕ) : ArithmeticFunction ℝ :=
  coprimeRestriction M (liouvilleSign.pmul
    (prodPrimeFactors (fun p => (-1 : ℝ) / ((p : ℝ) - 1))))

theorem jWeight_multiplicative (M : ℕ) :
    (jWeight M).IsMultiplicative :=
  coprimeRestriction_multiplicative M
    (liouvilleSign_multiplicative.pmul (IsMultiplicative.prodPrimeFactors _))

theorem jWeight_one (M : ℕ) : jWeight M 1 = 1 :=
  (jWeight_multiplicative M).map_one

theorem jWeight_eq_zero {M n : ℕ} (hn : ¬n.Coprime M) :
    jWeight M n = 0 := by simp [jWeight, coprimeRestriction_apply, hn]

theorem jWeight_prime_pow (M : ℕ) {p k : ℕ} (hp : p.Prime) :
    jWeight M (p ^ (k + 1)) =
      if p.Coprime M then (-1 : ℝ) ^ k * (1 / ((p : ℝ) - 1)) else 0 := by
  rw [jWeight, coprimeRestriction_apply]
  simp only [Nat.coprime_pow_left_iff (Nat.succ_pos k)]
  split_ifs
  · rw [pmul_apply, liouvilleSign_apply (pow_ne_zero _ hp.ne_zero),
      cardFactors_apply_prime_pow hp, prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero)]
    rw [Nat.primeFactors_pow _ (Nat.succ_ne_zero k), hp.primeFactors, prod_singleton, pow_succ]
    ring
  · rfl


theorem jNumeratorKernel_apply (M n : ℕ) :
    jNumeratorKernel M n = if Squarefree n ∧ n.Coprime M then
      ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) else 0 := by
  classical
  rw [jNumeratorKernel, pmul_apply, squarefreeKernel_apply]
  split_ifs with h
  · rw [one_mul, prodPrimeFactors_apply h.1.ne_zero]
  · rw [zero_mul]

theorem jNumeratorKernel_prime_pow (M : ℕ) {p k : ℕ} (hp : p.Prime) :
    jNumeratorKernel M (p ^ (k + 1)) =
      if k = 0 ∧ p.Coprime M then (p : ℝ) / ((p : ℝ) - 1) else 0 := by
  simp only [jNumeratorKernel_apply, Nat.squarefree_pow_iff hp.ne_one (Nat.succ_ne_zero k),
    Nat.coprime_pow_left_iff (Nat.succ_pos k),
    Nat.primeFactors_pow _ (Nat.succ_ne_zero k), hp.primeFactors, prod_singleton]
  simp [hp.squarefree]


/-- Pointwise squarefree convolution, proved by multiplicativity and prime powers. -/
theorem jNumerator_convolution (M : ℕ) :
    squarefreeKernel M * jWeight M = jNumeratorKernel M := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((squarefreeKernel_multiplicative M).mul (jWeight_multiplicative M))
    _ (jNumeratorKernel_multiplicative M)).mpr
  intro p k hp
  cases k with
  | zero => simp [mul_apply_one, squarefreeKernel_one, jWeight_one,
      (jNumeratorKernel_multiplicative M).map_one]
  | succ k =>
    rw [squarefreeKernel_convolve_prime_pow M _ hp,
      jWeight_prime_pow M hp, jNumeratorKernel_prime_pow M hp]
    by_cases hc : p.Coprime M
    · cases k with
      | zero =>
        simp only [hc, and_self, if_true, pow_zero, one_mul, jWeight_one]
        have hp' : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
        split_ifs <;> simp_all
        field_simp [hp'] <;> ring
      | succ k =>
        rw [jWeight_prime_pow M hp]
        simp only [hc, Nat.succ_ne_zero, false_and, if_false, if_true, one_mul, pow_succ]
        split_ifs
        simp_all
    · split_ifs <;> simp_all

end BrunTitchmarsh
