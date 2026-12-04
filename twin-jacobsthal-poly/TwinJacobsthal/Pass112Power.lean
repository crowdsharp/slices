import TwinJacobsthal.Pass112Family

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass112
noncomputable section

def powerBudget (z k : ℝ) : ℝ :=
  (1/mainCoefficient k)*z^(2*k+1)*(Real.log z)^4

def powerLength (z k : ℝ) : ℕ := ⌊powerBudget z k⌋₊+1

theorem lengthBudget_le_powerBudget {z k : ℝ} (hz : 19 ≤ z)
    (hk : 3 ≤ k) (hd : 812/25 < cubicDenominator k) :
    lengthBudget z k ≤ powerBudget z k := by
  have hzpos : 0 < z := by linarith
  have hc := mainCoefficient_pos hd
  have hw : 1 ≤ z^k := Real.one_le_rpow (by linarith) (by linarith)
  have hsum : (z^k+1)^2 ≤ 4*(z^k)^2 := by nlinarith only [hw]
  have hK : (z-2)*(z^k+1)^2 ≤ 4*z*(z^k)^2 := by
    have h1 := mul_le_mul_of_nonneg_right (show z-2 ≤ z by linarith) (sq_nonneg (z^k+1))
    have h2 := mul_le_mul_of_nonneg_left hsum hzpos.le
    linarith only [h1,h2]
  have hp : z^(2*k+1) = z*(z^k)^2 := by
    rw [Real.rpow_add hzpos,Real.rpow_one,show 2*k=k*2 by ring,
      Real.rpow_mul hzpos.le,Real.rpow_two]
    ring
  have hC : 0 ≤ 1/(4*mainCoefficient k) := by positivity
  have hlog : 0 ≤ (Real.log z)^4 := by positivity
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hC) hlog
  unfold lengthBudget powerBudget
  rw [hp]
  convert h using 1 <;> ring

theorem explicitLength_le_powerLength {z k : ℝ} (hz : 19 ≤ z)
    (hk : 3 ≤ k) (hd : 812/25 < cubicDenominator k) :
    explicitLength z k ≤ powerLength z k := by
  exact Nat.add_le_add_right (Nat.floor_le_floor (lengthBudget_le_powerBudget hz hk hd)) 1

end
end TwinJacobsthal.Pass112
