import Goldbach.Rung0WheelDeleted

/-! An explicit choice of Richert parameters closes the target log caps
through 3240000, independently of the frozen source endpoint pipeline. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
open SelbergCounting

theorem log1600_pos : 0 < Real.log 1600 := Real.log_pos (by norm_num)

theorem log3240000_upper : Real.log 3240000 ≤ (41/20 : ℝ)*Real.log 1600 := by
  have h := Real.strictMonoOn_log.monotoneOn
    (show (0 : ℝ) < 3240000^20 by positivity) (show (0 : ℝ) < 1600^41 by positivity)
    (show (3240000 : ℝ)^20 ≤ 1600^41 by norm_num)
  rw [Real.log_pow,Real.log_pow] at h
  norm_num at h
  linarith

theorem log_ratio_le {N : ℕ} (hN : 0 < N) (hmax : N ≤ 3240000) :
    Real.log (N : ℝ)/Real.log 1600 ≤ (41/20 : ℝ) := by
  apply (div_le_iff₀ log1600_pos).mpr
  exact (Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hmax)).trans log3240000_upper

theorem uniform_joint_log_caps {N : ℕ} (hN : 0 < N) (hmax : N ≤ 3240000) :
    (19/10 : ℝ) ≤ (5+1)-2*Real.log (N : ℝ)/Real.log 1600 ∧
    (19/10 : ℝ) ≤ (3+1)-Real.log (N : ℝ)/Real.log 1600 := by
  have h := log_ratio_le hN hmax
  rw [mul_div_assoc]
  constructor <;> linarith

theorem component_joint_log_caps {N a b : ℕ} (hmax : N ≤ 3240000)
    (ha : 0 < a) (hb : 0 < b) (haN : a ≤ N) (hbN : b ≤ N) :
    (19/10 : ℝ) ≤ ((5 : ℕ)+1)-(Real.log (a : ℝ)+Real.log (b : ℝ))/Real.log 1600 ∧
    (19/10 : ℝ) ≤ ((3 : ℕ)+1)-Real.log (a : ℝ)/Real.log 1600 ∧
    (19/10 : ℝ) ≤ ((3 : ℕ)+1)-Real.log (b : ℝ)/Real.log 1600 := by
  have h := uniform_joint_log_caps (ha.trans_le haN) hmax
  exact log_caps_of_upper (R:=5) (ra:=3) (rb:=3) log1600_pos ha hb haN hbN h.1 h.2 h.2

end Rung0
end LogGridDP
end Goldbach
