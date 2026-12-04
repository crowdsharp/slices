import TwinJacobsthal.RoughSquarefreeCounting

open Filter Topology Asymptotics
namespace TwinJacobsthal
noncomputable section

theorem power_mul_log_isLittleO_powerLogScale (a b : ℝ) (hab : a < b) :
    (fun x : ℝ => x ^ a * Real.log x) =o[atTop] powerLogScale b := by
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact fun h => False.elim ((powerLogScale_pos b hx).ne' h)
  · have h := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (sub_pos.mpr hab)).tendsto_div_nhds_zero
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have he := Real.rpow_natCast (Real.log x) 3
    norm_num only [Nat.cast_ofNat] at he
    rw [he]
    calc
      (Real.log x) ^ 3 / x ^ (b - a) =
          (x ^ a / powerLogScale b x) * Real.log x := by rw [powerLogScale_ratio a b hx]; ring
      _ = (x ^ a * Real.log x) / powerLogScale b x := by ring

theorem power_mul_one_add_log_isLittleO (a b : ℝ) (hab : a < b) :
    (fun x : ℝ => x ^ a * (1 + Real.log x)) =o[atTop] powerLogScale b := by
  simpa only [mul_add, mul_one] using
    (power_isLittleO_powerLogScale a b hab).add (power_mul_log_isLittleO_powerLogScale a b hab)

/-- The logarithm of a positive power plus one has at most logarithmic growth. -/
theorem power_mul_log_power_isBigO (a : ℝ) {β : ℝ} (hβ : 0 < β) :
    (fun x : ℝ => x ^ a * (1 + Real.log (x ^ β + 1))) =O[atTop]
      (fun x : ℝ => x ^ a * (1 + Real.log x)) := by
  apply IsBigO.of_bound (1 + Real.log 2 + β)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hpow := Real.rpow_pos_of_pos hx0 a
  have hpowβ := Real.rpow_pos_of_pos hx0 β
  have hlog := (Real.log_pos hx).le
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlarge : 1 ≤ x ^ β := Real.one_le_rpow hx.le hβ.le
  have hlogβ : 0 ≤ Real.log (x ^ β + 1) := Real.log_nonneg (by linarith)
  have hupper : Real.log (x ^ β + 1) ≤ Real.log 2 + β * Real.log x := by
    have hl := Real.log_le_log (by positivity : 0 < x ^ β + 1)
      (show x ^ β + 1 ≤ 2 * x ^ β by linarith)
    rwa [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hpowβ.ne', Real.log_rpow hx0] at hl
  have hbound : 1 + Real.log (x ^ β + 1) ≤ (1 + Real.log 2 + β) * (1 + Real.log x) := by
    nlinarith [mul_nonneg hlog2 hlog]
  simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpow.le (by linarith : 0 ≤ 1 + Real.log (x ^ β + 1))),
    abs_of_nonneg (mul_nonneg hpow.le (by linarith : 0 ≤ 1 + Real.log x))]
  nlinarith [mul_le_mul_of_nonneg_left hbound hpow.le]

/-- The extra quotient-counting logarithm is harmless with a positive exponent gap. -/
theorem power_mul_log_power_isLittleO (a b : ℝ) (hab : a < b) {β : ℝ} (hβ : 0 < β) :
    (fun x : ℝ => x ^ a * (1 + Real.log (x ^ β + 1))) =o[atTop] powerLogScale b := by
  exact (power_mul_log_power_isBigO a hβ).trans_isLittleO
    (power_mul_one_add_log_isLittleO a b hab)

/-- All four terms in the finite counting bound at ideal real power scales.
Connecting natural interval endpoints and integer cutoffs to this scale is separate. -/
def millsSquarefreeCountingScale (β δ α x : ℝ) : ℝ :=
  millsSquarefreeErrorScale β δ α x + x ^ (β - 1 - α) * (1 + Real.log (x ^ β + 1))

theorem millsSquarefreeCountingScale_isLittleO {β δ α : ℝ} (hδ : 0 < δ)
    (hα : 1 / 2 < α ∧ α < β - 1) :
    millsSquarefreeCountingScale β δ α =o[atTop] powerLogScale (β - 1) := by
  have hβ : 0 < β := by linarith [hα.1, hα.2]
  exact ((millsSquarefreeErrorScale_isLittleO_iff β α hδ).mpr hα).add
    (power_mul_log_power_isLittleO (β - 1 - α) (β - 1) (by linarith [hα.1]) hβ)

theorem millsSquarefreeCountingScale_balanced_isLittleO {β δ : ℝ}
    (hβ : 3 / 2 < β) (hδ : 0 < δ) :
    millsSquarefreeCountingScale β δ (β / 3) =o[atTop] powerLogScale (β - 1) := by
  exact millsSquarefreeCountingScale_isLittleO hδ (by constructor <;> linarith)

end
end TwinJacobsthal
