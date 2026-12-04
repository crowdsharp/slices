import TwinJacobsthal.Pass113Scale

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass114
noncomputable section

/-- A single Taylor term suffices to reduce the exponent margin to 1/100. -/
theorem million_log_four_le_hundredth {z : ℝ} (hz : Real.exp 6000 ≤ z) :
    1000000*(Real.log z)^4 ≤ z^(1/100:ℝ) := by
  have z0 : 0 < z := (Real.exp_pos _).trans_le hz
  let l := Real.log z
  have hl : 6000 ≤ l := (Real.le_log_iff_exp_le z0).mpr hz
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6000) hl 28
  have hpow := mul_le_mul_of_nonneg_right hp (show 0 ≤ l^4 by positivity)
  have hcoef : (1000000:ℝ) ≤ 6000^28/(100^32*(Nat.factorial 32:ℝ)) := by
    norm_num [Nat.factorial]
  have hfirst := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ l^4 by positivity)
  have hsecond := div_le_div_of_nonneg_right hpow
    (show (0:ℝ) ≤ 100^32*(Nat.factorial 32:ℝ) by positivity)
  have ht : 1000000*l^4 ≤ (l/100)^32/(Nat.factorial 32:ℝ) := by
    calc
      _ ≤ (6000^28/(100^32*(Nat.factorial 32:ℝ)))*l^4 := hfirst
      _ = (6000^28*l^4)/(100^32*(Nat.factorial 32:ℝ)) := by ring
      _ ≤ (l^28*l^4)/(100^32*(Nat.factorial 32:ℝ)) := hsecond
      _ = _ := by ring
  have he := ht.trans (Real.pow_div_factorial_le_exp (l/100) (show 0 ≤ l/100 by linarith) 32)
  have heq : Real.exp (l/100) = z^(1/100:ℝ) := by
    rw [Real.rpow_def_of_pos z0]
    dsimp [l]
    congr 1
    ring
  rw [heq] at he
  exact he

end
end TwinJacobsthal.Pass114
