import TwinBrunSieve.H6LocalMajorants

namespace TwinBrunSieve
set_option maxHeartbeats 1000000

theorem fifthRoot_pow_five {x : ℝ} (hx : 0 ≤ x) : (x^(1/5 : ℝ))^5 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem twoFifths_pow_five {x : ℝ} (hx : 0 ≤ x) : (x^(2/5 : ℝ))^5 = x^2 := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem rational_twoFifths_upper {n : ℕ} {q : ℚ} (hq : 0 ≤ q)
    (hc : (n : ℚ)^2 ≤ q^5) : (n : ℝ)^(2/5 : ℝ) ≤ (q : ℝ) := by
  apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by exact_mod_cast hq)
  rw [twoFifths_pow_five (Nat.cast_nonneg n)]
  exact_mod_cast hc

theorem rational_fifthRoot_lower {n : ℕ} {q : ℚ} (hc : q^5 ≤ n) :
    (q : ℝ) ≤ (n : ℝ)^(1/5 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [fifthRoot_pow_five (Nat.cast_nonneg n)]
  exact_mod_cast hc

theorem negative_fifths_upper {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hl : t ≤ x^(1/5 : ℝ)) (k : ℕ) :
    x^(-((k : ℝ)/5)) ≤ (t^k)⁻¹ := by
  have he : x^(-((k : ℝ)/5)) = ((x^(1/5 : ℝ))^k)⁻¹ := by
    rw [show -((k : ℝ)/5)=(1/5 : ℝ)*(-(k : ℝ)) by ring,
      Real.rpow_mul hx.le,Real.rpow_neg (Real.rpow_nonneg hx.le _),Real.rpow_natCast]
  rw [he]
  simpa only [one_div] using one_div_le_one_div_of_le (pow_pos ht k)
    (pow_le_pow_left₀ ht.le hl k)

def rationalH6RawUpper (n : ℕ) (r : ℚ) : ℚ :=
  (4/((n : ℚ)-2))*(r^3)⁻¹+((3*n+2)/((n : ℚ)-2))*(r^6)⁻¹+
    (2/((n : ℚ)-2))*(r^4)⁻¹

theorem h6RawLocalMajorant_rational_upper {n : ℕ} {r : ℚ} (hn : 3 ≤ n)
    (hr : 0 < r) (hc : r^5 ≤ n) : h6RawLocalMajorant n ≤ (rationalH6RawUpper n r : ℝ) := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn2 : (0 : ℝ) < (n : ℝ)-2 := by linarith
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 := negative_fifths_upper hn0 hrR (rational_fifthRoot_lower hc) 3
  have h2 := negative_fifths_upper hn0 hrR (rational_fifthRoot_lower hc) 6
  have h3 := negative_fifths_upper hn0 hrR (rational_fifthRoot_lower hc) 4
  unfold rationalH6RawUpper h6RawLocalMajorant
  push_cast
  norm_num only [Nat.cast_ofNat] at h1 h2 h3
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
      (mul_le_mul_of_nonneg_left h2 (by positivity)))
    (mul_le_mul_of_nonneg_left h3 (by positivity))

def rationalH6TerminalUpper (r : ℚ) : ℚ := (40/3)*(r^3)⁻¹+30*r⁻¹+5*(r^4)⁻¹

theorem h6TerminalBound_rational_upper {n : ℕ} {r : ℚ} (hn : 0 < n)
    (hr : 0 < r) (hc : r^5 ≤ n) : h6TerminalBound 6 n ≤ (rationalH6TerminalUpper r : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 := negative_fifths_upper hnR hrR (rational_fifthRoot_lower hc) 3
  have h2 := negative_fifths_upper hnR hrR (rational_fifthRoot_lower hc) 1
  have h3 := negative_fifths_upper hnR hrR (rational_fifthRoot_lower hc) 4
  unfold rationalH6TerminalUpper h6TerminalBound
  push_cast
  norm_num only [Nat.cast_ofNat,Nat.cast_one,pow_one] at h1 h2 h3
  norm_num only [show (5 : ℝ)*6=30 by norm_num]
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 40/3))
      (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 30)))
    (mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 5))

end TwinBrunSieve
