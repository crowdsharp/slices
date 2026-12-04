import TwinJacobsthal.QMassTailBound

open scoped BigOperators
namespace TwinJacobsthal

noncomputable section

theorem three_quarter_lower_of_fourth_power {n m : ℕ}
    (h : m^4≤n^3*100^4) : (m:ℝ)/100≤(n:ℝ)^(3/4:ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), div_pow]
  norm_num
  have hn3 : (n:ℝ)^(3:ℝ)=(n:ℝ)^(3:ℕ) := by simpa using Real.rpow_natCast (n:ℝ) 3
  rw [hn3]
  have hr : (m:ℝ)^4≤(n:ℝ)^3*(100:ℝ)^4 := by exact_mod_cast h
  norm_num at hr
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<100000000)).mpr hr

end
end TwinJacobsthal
