import TwinJacobsthal.ContourConvolution
import TwinJacobsthal.SixWheelReciprocalLimits

namespace TwinJacobsthal
noncomputable section

theorem qContourCorrection_prime_abs_bound {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    |qContourCorrection p| ≤ 10/(p:ℝ) := by
  have h : (5:ℝ) ≤ p := by exact_mod_cast h5
  have hd : 0 < (p:ℝ)-2 := by linarith
  rw [qContourCorrection_prime hp h5, abs_of_nonneg (by positivity)]
  apply (div_le_div_iff₀ hd (by linarith : (0:ℝ)<p)).mpr
  linarith

theorem qContourCorrection_square_abs_bound {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    |qContourCorrection (p^2)| ≤ 7 := by
  have h : (5:ℝ) ≤ p := by exact_mod_cast h5
  have hd : 0 < (p:ℝ)-2 := by linarith
  rw [qContourCorrection_prime_square hp h5, neg_div, abs_neg,
    abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ hd).mpr
  linarith

theorem qContourCorrection_cube_abs_bound {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    |qContourCorrection (p^3)| ≤ 4 := by
  have h : (5:ℝ) ≤ p := by exact_mod_cast h5
  have hd : 0 < (p:ℝ)-2 := by linarith
  rw [qContourCorrection_prime_cube hp h5, abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ hd).mpr
  linarith

theorem gContourCorrection_prime_abs_bound {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    |gContourCorrection p| ≤ 7/(p:ℝ)^2 := by
  have h : (5:ℝ) ≤ p := by exact_mod_cast h5
  have hd : 0 < (p:ℝ)-2 := by linarith
  rw [gContourCorrection_prime hp h5, abs_of_nonneg (by positivity)]
  apply (div_le_div_iff₀ (by positivity : 0<(p:ℝ)*((p:ℝ)-2))
    (by positivity : 0<(p:ℝ)^2)).mpr
  nlinarith

theorem gContourCorrection_square_abs_bound {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    |gContourCorrection (p^2)| ≤ 6/(p:ℝ)^2 := by
  have h : (5:ℝ) ≤ p := by exact_mod_cast h5
  have hd : 0 < (p:ℝ)-2 := by linarith
  rw [gContourCorrection_prime_square hp h5, neg_div, abs_neg,
    abs_of_nonneg (by positivity)]
  rw [mul_comm ((p:ℝ)^2), div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right ?_ (sq_nonneg (p:ℝ))
  apply (div_le_iff₀ hd).mpr
  linarith

theorem gContourCorrection_cube_abs_bound {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    |gContourCorrection (p^3)| ≤ 4/(p:ℝ)^3 := by
  have h : (5:ℝ) ≤ p := by exact_mod_cast h5
  have hd : 0 < (p:ℝ)-2 := by linarith
  rw [gContourCorrection_prime_cube hp h5, abs_of_nonneg (by positivity)]
  have hlocal : 2/((p:ℝ)-2) ≤ 4/(p:ℝ) := by
    apply (div_le_div_iff₀ hd (by linarith : (0:ℝ)<p)).mpr
    linarith
  have ht := div_le_div_of_nonneg_right hlocal (sq_nonneg (p:ℝ))
  convert ht using 1 <;> field_simp <;> ring

theorem prime_lt_five_cases {p : ℕ} (hp : p.Prime) (h5 : ¬5 ≤ p) : p=2 ∨ p=3 := by
  have hp2 := hp.two_le
  interval_cases p <;> first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim ((by decide : ¬Nat.Prime 4) hp)

theorem qContourCorrection_small_prime_pow {p k : ℕ} (hp : p=2 ∨ p=3) (hk : 0<k) :
    qContourCorrection (p^k)=0 := by
  apply qContourCorrection_eq_zero
  rcases hp with rfl | rfl <;> rw [Nat.coprime_pow_left_iff hk] <;> decide

theorem gContourCorrection_small_prime_pow {p k : ℕ} (hp : p=2 ∨ p=3) (hk : 0<k) :
    gContourCorrection (p^k)=0 := by
  apply gContourCorrection_eq_zero
  rcases hp with rfl | rfl <;> rw [Nat.coprime_pow_left_iff hk] <;> decide

end
end TwinJacobsthal
