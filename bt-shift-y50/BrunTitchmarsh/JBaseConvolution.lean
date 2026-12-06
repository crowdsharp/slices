import BrunTitchmarsh.JArithmetic
import Mathlib.NumberTheory.Harmonic.Bounds

/-! The Mobius inversion coefficient for the remaining base J constant. -/
namespace BrunTitchmarsh
open Finset ArithmeticFunction

noncomputable def jBaseWeight : ArithmeticFunction ℝ :=
  (moebius : ArithmeticFunction ℝ) * jNumeratorKernel 1

theorem jBaseWeight_multiplicative : jBaseWeight.IsMultiplicative :=
  isMultiplicative_moebius.intCast.mul (jNumeratorKernel_multiplicative 1)

theorem jBaseWeight_one : jBaseWeight 1 = 1 := jBaseWeight_multiplicative.map_one

theorem jBaseWeight_convolution :
    (zeta : ArithmeticFunction ℝ) * jBaseWeight = jNumeratorKernel 1 := by
  rw [jBaseWeight, ← mul_assoc, coe_zeta_mul_coe_moebius, one_mul]

theorem moebius_convolve_prime_pow (g : ArithmeticFunction ℝ) {p k : ℕ} (hp : p.Prime) :
    ((moebius : ArithmeticFunction ℝ) * g) (p ^ (k + 1)) =
      g (p ^ (k + 1)) - g (p ^ k) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => (moebius : ArithmeticFunction ℝ) a * g b),
    Nat.sum_divisors_prime_pow hp]
  rw [sum_eq_add 0 1 (by decide)]
  · simp only [intCoe_apply, pow_zero, moebius_apply_one, Int.cast_one, Nat.div_one, one_mul, pow_one,
      moebius_apply_prime hp, Int.cast_neg, neg_mul]
    have hdiv : p ^ (k + 1) / p = p ^ k := by
      simpa using Nat.pow_div (show 1 ≤ k + 1 by omega) hp.pos
    rw [hdiv]
    ring
  · intro j _ hj
    rw [intCoe_apply, moebius_apply_prime_pow hp hj.1, if_neg hj.2, Int.cast_zero, zero_mul]
  · intro h
    exact False.elim (h (mem_range.mpr (by omega)))
  · intro h
    exact False.elim (h (mem_range.mpr (by omega)))

theorem jBaseWeight_prime (p : ℕ) (hp : p.Prime) :
    jBaseWeight p = 1 / ((p : ℝ) - 1) := by
  have h := moebius_convolve_prime_pow (jNumeratorKernel 1) (k := 0) hp
  simp only [Nat.zero_add, pow_one, pow_zero] at h
  rw [jBaseWeight, h, (jNumeratorKernel_multiplicative 1).map_one]
  have hnum := jNumeratorKernel_prime_pow 1 (k := 0) hp
  simp only [Nat.zero_add, pow_one, Nat.coprime_one_right, true_and, if_true] at hnum
  rw [hnum, if_pos (Nat.coprime_one_right p)]
  have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  field_simp <;> ring

theorem jBaseWeight_prime_sq (p : ℕ) (hp : p.Prime) :
    jBaseWeight (p ^ 2) = -(p : ℝ) / ((p : ℝ) - 1) := by
  rw [jBaseWeight, moebius_convolve_prime_pow _ hp]
  rw [jNumeratorKernel_prime_pow 1 hp, jNumeratorKernel_prime_pow 1 hp]
  norm_num
  ring

theorem jBaseWeight_prime_high (p k : ℕ) (hp : p.Prime) :
    jBaseWeight (p ^ (k + 3)) = 0 := by
  rw [jBaseWeight, moebius_convolve_prime_pow _ hp]
  rw [jNumeratorKernel_prime_pow 1 hp, jNumeratorKernel_prime_pow 1 hp]
  simp

noncomputable def reciprocalKernel : ArithmeticFunction ℝ :=
  ⟨fun n => 1 / (n : ℝ), by simp⟩

noncomputable def jBaseDivWeight : ArithmeticFunction ℝ :=
  ⟨fun n => jBaseWeight n / (n : ℝ), by simp⟩

theorem jBaseDivWeight_convolution (n : ℕ) :
    (jBaseDivWeight * reciprocalKernel) n = jNumeratorKernel 1 n / (n : ℝ) := by
  rw [← jBaseWeight_convolution, mul_comm (zeta : ArithmeticFunction ℝ),
    ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, sum_div]
  apply sum_congr rfl
  rintro ⟨d,m⟩ hdm
  have hprod := (Nat.mem_divisorsAntidiagonal.mp hdm).1
  have hn := (Nat.mem_divisorsAntidiagonal.mp hdm).2
  have hm : m ≠ 0 := by intro h; simp [h] at hprod; omega
  change jBaseWeight d / (d : ℝ) * (1 / (m : ℝ)) = jBaseWeight d * (zeta m : ℝ) / n
  rw [zeta_apply_ne hm, Nat.cast_one, mul_one, ← hprod, Nat.cast_mul]
  ring

theorem sum_reciprocalKernel (N : ℕ) :
    (∑ n ∈ Icc 1 N, reciprocalKernel n) = (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  simp only [reciprocalKernel, ArithmeticFunction.coe_mk, ZeroHom.coe_mk, one_div]

/-- Exact harmonic convolution for the same J used by the sieve weights. -/
theorem jSum_one_harmonic_convolution (X : ℝ) :
    jSum 1 X = ∑ d ∈ Icc 1 ⌊X⌋₊,
      (jBaseWeight d / (d : ℝ)) * (harmonic ⌊X / d⌋₊ : ℝ) := by
  rw [jSum_eq_sum]
  simp_rw [← jBaseDivWeight_convolution]
  rw [sum_dirichlet_convolution]
  simp only [sum_reciprocalKernel, Nat.floor_div_natCast]
  rfl

end BrunTitchmarsh
