import Oppermann.Monotonicity
import Oppermann.Window1Exact

/-! Kernel-checked integer-power certificates imply real fractional-power bounds.
No floating-point or external numerical evaluator is used by these proofs. -/
namespace Oppermann

theorem rpow_fraction_nat_power {x : ℝ} (hx : 0 ≤ x) {m n : ℕ} (hn : 0 < n) :
    (x ^ ((m : ℝ)/n))^n = x^m := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, div_mul_cancel₀ _ hnR, Real.rpow_natCast]

theorem rpow_lower_of_integer_certificate {N a b m n : ℕ}
    (_hN : 0 < N) (hb : 0 < b) (hn : 0 < n)
    (hcert : a^n < b^n*N^m) :
    (a : ℝ)/b < (N : ℝ)^((m : ℝ)/n) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hcertR : (a : ℝ)^n < (b : ℝ)^n*(N : ℝ)^m := by exact_mod_cast hcert
  have hp : ((a : ℝ)/b)^n < (N : ℝ)^m := by
    rw [div_pow]
    apply (div_lt_iff₀ (pow_pos hbR n)).mpr
    nlinarith [hcertR]
  rw [← rpow_fraction_nat_power hN0 hn] at hp
  exact lt_of_pow_lt_pow_left₀ n (Real.rpow_nonneg hN0 _) hp

theorem negative_rpow_upper_of_integer_certificate {N a b m n : ℕ}
    (hN : 0 < N) (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (hcert : b^n < a^n*N^m) :
    (N : ℝ)^(-((m : ℝ)/n)) < (a : ℝ)/b := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have h := rpow_lower_of_integer_certificate hN ha hn hcert
  rw [Real.rpow_neg hNpos.le]
  apply (inv_lt_comm₀ (Real.rpow_pos_of_pos hNpos _) (div_pos haR hbR)).mpr
  simpa only [inv_div] using h

/-- Logarithmic sieve ratio when the level is chosen as z^s=X^(s/k). -/
theorem rpow_level_ratio {X k s : ℝ} (hX : 1 < X) (hk : 0 < k) :
    Real.log (X ^ (s/k))/Real.log (X ^ (1/k)) = s := by
  have hXpos : 0 < X := by linarith
  have hl := (Real.log_pos hX).ne'
  simp only [Real.log_rpow hXpos]
  field_simp

theorem rpow_level_ge_square {X k s : ℝ} (hX : 1 < X) (hk : 0 < k) (hs : 2 ≤ s) :
    (X ^ (1/k))^2 ≤ X ^ (s/k) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ X)]
  apply Real.rpow_le_rpow_of_exponent_le hX.le
  norm_num
  have h := div_le_div_of_nonneg_right hs hk.le
  simpa only [div_eq_mul_inv, mul_comm] using h

end Oppermann
