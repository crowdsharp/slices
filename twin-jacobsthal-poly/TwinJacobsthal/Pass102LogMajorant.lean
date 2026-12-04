import TwinJacobsthal.Pass102LogTable
import TwinJacobsthal.Pass102LogTaylor
import Mathlib.Tactic.FieldSimp

namespace TwinJacobsthal.Pass102.DPMesh

/-- All tabulated interior increments majorize twice the true logarithmic increment. -/
theorem real_log_step {i : ℕ} (hi : 0 < i) (ht : i < 32768) :
    2*Real.log (1+1/(i:ℝ)) ≤ (logStep i:ℝ)/(10:ℝ)^15 := by
  have hp : 0 < logDenominator i := by unfold logDenominator; positivity
  have hr := Nat.mod_lt (logNumerator i+logDenominator i-1) hp
  have he := Nat.div_add_mod (logNumerator i+logDenominator i-1) (logDenominator i)
  have hn : logNumerator i ≤ logDenominator i * logStep i := by
    rw [exact_log_ceiling hi ht]
    omega
  have hil : 3*i ≤ 6*i^2+2 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    simp only [Nat.succ_eq_add_one]
    nlinarith only [Nat.zero_le k, Nat.zero_le (k^2)]
  have hc : ((logNumerator i:ℕ):ℝ) ≤ ((logDenominator i:ℕ):ℝ)*(logStep i:ℝ) := by exact_mod_cast hn
  simp only [logNumerator,logDenominator,Nat.cast_mul,Nat.cast_sub hil,Nat.cast_add,
    Nat.cast_pow,Nat.cast_ofNat] at hc
  have ip : (0 : ℝ) < i := by exact_mod_cast hi
  calc
    2*Real.log (1+1/(i:ℝ)) ≤ 2*(1/(i:ℝ)-(1/(i:ℝ))^2/2+(1/(i:ℝ))^3/3) :=
      mul_le_mul_of_nonneg_left (log_cubic_majorant (by positivity)) (by norm_num)
    _ = (6*(i:ℝ)^2+2-3*i)/(3*(i:ℝ)^3) := by field_simp; ring
    _ ≤ (logStep i:ℝ)/(10:ℝ)^15 := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith only [hc])

end TwinJacobsthal.Pass102.DPMesh
