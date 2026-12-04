import TwinBrunSieve.KernelConvergence

namespace TwinBrunSieve

theorem kernel_log_moment_bound (a ε : ℝ) (hε : 0 < ε) (k n : ℕ) :
    kernelAbsWeight a n * |Real.log (n : ℝ)|^k ≤
      (ε^k)⁻¹ * kernelAbsWeight (a+ε*(k : ℝ)) n := by
  by_cases hn : n=0
  · subst n; simp [kernelAbsWeight_zero]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hl : |Real.log (n : ℝ)| ≤ (n : ℝ)^ε/ε := by
    rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))]
    exact Real.log_natCast_le_rpow_div n hε
  calc
    _ ≤ kernelAbsWeight a n * ((n : ℝ)^ε/ε)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hl k) (kernelAbsWeight_nonneg a n)
    _ = _ := by
      unfold kernelAbsWeight
      rw [div_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg n) ε k,Real.rpow_add hnpos]
      ring

/-- Every logarithmic moment is absolutely convergent, with any weight
exponent strictly below one half. -/
theorem kernel_weighted_log_abs_summable {a : ℝ} (ha : a < 1/2) (k : ℕ) :
    Summable (fun n : ℕ => kernelAbsWeight a n * |Real.log (n : ℝ)|^k) := by
  let ε : ℝ := (1/2-a)/(2*((k : ℝ)+1))
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hden : (0 : ℝ) < 2*((k : ℝ)+1) := by positivity
  have hε : 0 < ε := div_pos (by linarith) hden
  have heq : ε*(2*((k : ℝ)+1)) = 1/2-a := div_mul_cancel₀ _ (ne_of_gt hden)
  have hb : a+ε*(k : ℝ) < 1/2 := by nlinarith [mul_nonneg hε.le hk]
  exact Summable.of_nonneg_of_le
    (fun n => mul_nonneg (kernelAbsWeight_nonneg a n) (pow_nonneg (abs_nonneg _) _))
    (fun n => kernel_log_moment_bound a ε hε k n)
    ((kernelAbsWeight_summable hb).mul_left ((ε^k)⁻¹))

theorem kernel_weighted_log_summable {a : ℝ} (ha : a < 1/2) (k : ℕ) :
    Summable (fun n : ℕ => kernelSignedWeight a n * (Real.log (n : ℝ))^k) := by
  apply Summable.of_norm
  have he (n : ℕ) : ‖kernelSignedWeight a n * (Real.log (n : ℝ))^k‖ =
      kernelAbsWeight a n * |Real.log (n : ℝ)|^k := by
    rw [norm_mul,kernelSignedWeight_norm,norm_pow,Real.norm_eq_abs]
  exact (kernel_weighted_log_abs_summable ha k).congr (fun n => (he n).symm)

theorem kernel_log_abs_moments (k : ℕ) :
    Summable (fun n : ℕ => |(fiveRoughKernel n : ℝ)| * |Real.log (n : ℝ)|^k) := by
  simpa only [kernelAbsWeight,Real.rpow_zero,mul_one] using
    kernel_weighted_log_abs_summable (a:=0) (by norm_num) k

theorem kernel_log_moments (k : ℕ) :
    Summable (fun n : ℕ => (fiveRoughKernel n : ℝ) * (Real.log (n : ℝ))^k) := by
  simpa only [kernelSignedWeight,Real.rpow_zero,mul_one] using
    kernel_weighted_log_summable (a:=0) (by norm_num) k

end TwinBrunSieve
