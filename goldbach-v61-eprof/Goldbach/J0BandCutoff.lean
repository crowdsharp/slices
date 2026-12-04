import Goldbach.J0BandPolynomial

/-! A small logarithmic cutoff certificate, independent of the Rankin tables. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

theorem band_log_ge_twelve_of_180k {q : ℝ} (hq : 180000 ≤ q) :
    12 ≤ Real.log q := by
  apply (Real.le_log_iff_exp_le (by linarith : 0 < q)).mpr
  have he : Real.exp 1 ≤ (2719/1000 : ℝ) := by
    have := Real.exp_one_lt_d9
    linarith
  have hp := pow_le_pow_left₀ (Real.exp_pos 1).le he 12
  rw [← Real.exp_nat_mul] at hp
  norm_num at hp
  linarith

end ArithmeticSupports
end Goldbach
