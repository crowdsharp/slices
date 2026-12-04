import TwinJacobsthal.LogPowerMajorants

namespace TwinJacobsthal
noncomputable section

def kernelLogTerm (f : ℕ → ℝ) (k : ℕ) (n : ℕ) : ℝ := f n*(Real.log (n:ℝ))^k
def kernelLogMoment (f : ℕ → ℝ) (k : ℕ) : ℝ := ∑' n : ℕ, kernelLogTerm f k n

theorem abs_log_pow_le_sixtyfour_quarter {x : ℝ} (hx : 1≤x) {k : ℕ} (hk : k≤2) :
    |(Real.log x)^k| ≤ 64*x^(1/4:ℝ) := by
  have hp : 1≤x^(1/4:ℝ) := Real.one_le_rpow hx (by norm_num)
  interval_cases k
  · norm_num only [pow_zero, abs_one]
    linarith
  · simpa only [pow_one] using (abs_log_le_four_quarter_power hx).trans (by linarith)
  · rw [abs_of_nonneg (sq_nonneg (Real.log x))]
    exact log_sq_le_sixtyfour_quarter_power hx

theorem kernelLogTerm_abs_bound (f : ℕ → ℝ) (h0 : f 0=0) {k : ℕ} (hk : k≤2)
    (n : ℕ) : |kernelLogTerm f k n| ≤ 64*kernelAbsWeight f (1/4) n := by
  by_cases hn : n=0
  · simp [hn, kernelLogTerm, kernelAbsWeight, h0]
  · have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    unfold kernelLogTerm kernelAbsWeight
    rw [abs_mul]
    calc
      _ ≤ |f n| *(64*(n:ℝ)^(1/4:ℝ)) :=
        mul_le_mul_of_nonneg_left (abs_log_pow_le_sixtyfour_quarter hn1 hk) (abs_nonneg _)
      _ = _ := by ring

theorem kernelLogTerm_norm_summable (f : ℕ → ℝ) (h0 : f 0=0)
    (hf : Summable (kernelAbsWeight f (1/4))) {k : ℕ} (hk : k≤2) :
    Summable (fun n : ℕ => ‖kernelLogTerm f k n‖) := by
  apply (hf.mul_left 64).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  simpa only [Real.norm_eq_abs] using kernelLogTerm_abs_bound f h0 hk n

theorem kernelLogTerm_summable (f : ℕ → ℝ) (h0 : f 0=0)
    (hf : Summable (kernelAbsWeight f (1/4))) {k : ℕ} (hk : k≤2) :
    Summable (kernelLogTerm f k) := (kernelLogTerm_norm_summable f h0 hf hk).of_norm

end
end TwinJacobsthal
