import BrunTitchmarsh.JBaseConvolution
import BrunTitchmarsh.ThreeQuarterWeight

/-! Absolute convergence of the base coefficient, including its logarithmic moment. -/
namespace BrunTitchmarsh
open Finset ArithmeticFunction

theorem hasSum_of_three_terms {f : ℕ → ℝ} (hf : ∀ k, f (k + 3) = 0) :
    HasSum f (f 0 + f 1 + f 2) := by
  rw [← hasSum_nat_add_iff' 3]
  simp only [hf, sum_range_succ, sum_range_zero, zero_add, sub_self]
  exact hasSum_zero

theorem jBaseWeight_abs_hasSum_threeQuarter {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => |jBaseWeight (p ^ k)| / threeQuarterDenom (p ^ k))
      (1 + 1 / (((p : ℝ) - 1) * threeQuarterDenom p) +
        1 / (((p : ℝ) - 1) * Real.sqrt p)) := by
  have h := hasSum_of_three_terms (f := fun k => |jBaseWeight (p ^ k)| / threeQuarterDenom (p ^ k))
    (fun k => by dsimp only; rw [jBaseWeight_prime_high p k hp, abs_zero, zero_div])
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  convert h using 1
  simp only [pow_zero, pow_one, jBaseWeight_one, abs_one, threeQuarterDenom_one,
    div_one, jBaseWeight_prime p hp, jBaseWeight_prime_sq p hp, threeQuarterDenom_sq,
    abs_div, abs_neg, abs_of_pos hp0, abs_of_pos hp1]
  field_simp
  ring

theorem jBaseWeight_local_threeQuarter_le {p : ℕ} (hp : p.Prime) :
    1 / (((p : ℝ) - 1) * threeQuarterDenom p) +
      1 / (((p : ℝ) - 1) * Real.sqrt p) ≤ 16 / ((p : ℝ) * Real.sqrt p) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hs : 0 < Real.sqrt p := by positivity
  have hD : Real.sqrt p ≤ threeQuarterDenom p := by
    have h := mul_le_mul_of_nonneg_left (fourthRoot_ge_one hp.one_le) hs.le
    simpa only [mul_one, threeQuarterDenom] using h
  have hinv := one_div_le_one_div_of_le (mul_pos hp1 hs)
    (mul_le_mul_of_nonneg_left hD hp1.le)
  calc
    _ ≤ 1 / (((p : ℝ) - 1) * Real.sqrt p) + 1 / (((p : ℝ) - 1) * Real.sqrt p) := add_le_add_right hinv _
    _ = 2 / (((p : ℝ) - 1) * Real.sqrt p) := by ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ p - 2 by linarith) hs.le]

theorem jBaseWeight_threeQuarter_summable :
    Summable (fun n : ℕ => |jBaseWeight n| / threeQuarterDenom n) := by
  apply summable_multiplicative_of_local_majorant
    (a := fun p => 1 / (((p : ℝ) - 1) * threeQuarterDenom p) +
      1 / (((p : ℝ) - 1) * Real.sqrt p))
    (g := fun n => 16 / ((n : ℝ) * Real.sqrt n))
  · simp
  · simp [jBaseWeight_one, threeQuarterDenom_one]
  · intro n
    exact div_nonneg (abs_nonneg _) (threeQuarterDenom_nonneg n)
  · intro m n hc
    rw [jBaseWeight_multiplicative.map_mul_of_coprime hc, abs_mul,
      threeQuarterDenom_mul, mul_div_mul_comm]
  · intro p hp
    have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hp.one_le)
    exact add_nonneg (div_nonneg (by norm_num) (mul_nonneg hp1 (threeQuarterDenom_nonneg p)))
      (div_nonneg (by norm_num) (mul_nonneg hp1 (Real.sqrt_nonneg _)))
  · intro p hp
    convert jBaseWeight_abs_hasSum_threeQuarter hp using 1
    ring
  · intro n
    positivity
  · exact summable_inv_nat_mul_sqrt
  · intro p hp
    exact jBaseWeight_local_threeQuarter_le hp

theorem jBaseWeight_log_majorant_summable :
    Summable (fun n : ℕ => |jBaseWeight n| / (n : ℝ) * (1 + Real.log n)) := by
  apply Summable.of_norm_bounded _ (jBaseWeight_threeQuarter_summable.mul_left 5)
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := mul_le_mul_of_nonneg_left (one_add_log_div_le_threeQuarter hn1) (abs_nonneg (jBaseWeight n))
  convert h using 1 <;> ring

theorem jBaseWeight_abs_div_summable : Summable (fun n : ℕ => |jBaseWeight n| / (n : ℝ)) := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ jBaseWeight_log_majorant_summable
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  nlinarith [show (0 : ℝ) ≤ |jBaseWeight n| / n by positivity]

theorem jBaseWeight_div_summable : Summable (fun n : ℕ => jBaseWeight n / (n : ℝ)) := by
  apply Summable.of_norm
  simpa only [Real.norm_eq_abs, abs_div, Nat.abs_cast] using jBaseWeight_abs_div_summable

theorem jBaseWeight_log_summable :
    Summable (fun n : ℕ => jBaseWeight n / (n : ℝ) * Real.log n) := by
  apply Summable.of_norm_bounded _ jBaseWeight_log_majorant_summable
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast, abs_of_nonneg hlog]
  nlinarith [show (0 : ℝ) ≤ |jBaseWeight n| / n by positivity]

theorem jBaseWeight_hasSum_div_prime {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => jBaseWeight (p ^ k) / (p ^ k : ℕ)) 1 := by
  have h := hasSum_of_three_terms (f := fun k => jBaseWeight (p ^ k) / (p ^ k : ℕ))
    (fun k => by dsimp only; rw [jBaseWeight_prime_high p k hp, zero_div])
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  convert h using 1
  simp only [pow_zero, pow_one, jBaseWeight_one, Nat.cast_one, div_one,
    jBaseWeight_prime p hp, jBaseWeight_prime_sq p hp, Nat.cast_pow]
  field_simp
  ring

theorem jBaseWeight_sum_div : (∑' n : ℕ, jBaseWeight n / (n : ℝ)) = 1 := by
  have hn : Summable (fun n : ℕ => ‖jBaseWeight n / (n : ℝ)‖) := by
    simpa only [Real.norm_eq_abs, abs_div, Nat.abs_cast] using jBaseWeight_abs_div_summable
  have hm : ∀ {m n : ℕ}, m.Coprime n → jBaseWeight (m * n) / (m * n : ℕ) =
      (jBaseWeight m / m) * (jBaseWeight n / n) := by
    intro m n hc
    rw [jBaseWeight_multiplicative.map_mul_of_coprime hc, Nat.cast_mul, mul_div_mul_comm]
  have h := EulerProduct.eulerProduct_hasProd (f := fun n => jBaseWeight n / (n : ℝ))
    (by simp [jBaseWeight_one]) hm hn (by simp)
  have hprod : HasProd (fun _ : Nat.Primes => (1 : ℝ)) (∑' n : ℕ, jBaseWeight n / (n : ℝ)) := by
    convert h using 1
    funext p
    exact (jBaseWeight_hasSum_div_prime p.property).tsum_eq.symm
  exact hprod.unique hasProd_one

end BrunTitchmarsh
