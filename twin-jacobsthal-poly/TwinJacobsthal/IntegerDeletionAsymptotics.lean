import TwinJacobsthal.PowerIntervalBounds

open Filter Topology Asymptotics
namespace TwinJacobsthal
noncomputable section

theorem isBigO_mul_real_powers {f g : ℝ → ℝ} {a b : ℝ}
    (hf : f =O[atTop] (fun x : ℝ => x ^ a))
    (hg : g =O[atTop] (fun x : ℝ => x ^ b)) :
    (fun x : ℝ => f x * g x) =O[atTop] (fun x : ℝ => x ^ (a + b)) := by
  apply (hf.mul hg).congr' (Filter.Eventually.of_forall (fun _ => rfl))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (Real.rpow_add hx a b).symm

theorem one_add_log_polynomial_isBigO (F : ℝ → ℝ) {K β : ℝ} (hK : 0 ≤ K) (hβ : 0 < β)
    (hF : ∀ᶠ x : ℝ in atTop, 0 ≤ F x ∧ F x ≤ K * x ^ β) :
    (fun x : ℝ => 1 + Real.log (F x + 1)) =O[atTop] (fun x : ℝ => 1 + Real.log x) := by
  apply IsBigO.of_bound (1 + Real.log (K + 1) + β)
  filter_upwards [hF, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x := by linarith
  have hp := Real.rpow_pos_of_pos hx0 β
  have hp1 := Real.one_le_rpow hx1.le hβ.le
  have hlx := (Real.log_pos hx1).le
  have hlK : 0 ≤ Real.log (K + 1) := Real.log_nonneg (by linarith)
  have hlF : 0 ≤ Real.log (F x + 1) := Real.log_nonneg (by linarith [hx.1])
  have hb : Real.log (F x + 1) ≤ Real.log (K + 1) + β * Real.log x := by
    have h := Real.log_le_log (by linarith [hx.1] : 0 < F x + 1)
      (show F x + 1 ≤ (K + 1) * x ^ β by nlinarith [hx.2])
    rwa [Real.log_mul (by linarith : K + 1 ≠ 0) hp.ne', Real.log_rpow hx0] at h
  simp only [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 + Real.log (F x + 1)),
    abs_of_nonneg (by linarith : 0 ≤ 1 + Real.log x)]
  nlinarith [mul_nonneg hlK hlx]

theorem powerInterval_log_isBigO {β : ℝ} (hβ : 0 < β) (h : ℕ) :
    (fun x : ℝ => 1 + Real.log ((powerIntervalShiftedTop β h x : ℝ) + 1)) =O[atTop]
      (fun x : ℝ => 1 + Real.log x) := by
  apply one_add_log_polynomial_isBigO _ (K := 2 ^ β + 1 + 2 * h) (by positivity) hβ
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact ⟨Nat.cast_nonneg _, powerIntervalShiftedTop_bound hβ.le hx h⟩

theorem integer_rough_term_isLittleO {β δ : ℝ} (hβ : 1 ≤ β) (hδ : 0 < δ) :
    (fun x : ℝ => (powerIntervalSpan β x : ℝ) / (⌊x ^ δ⌋₊ : ℝ)) =o[atTop]
      powerLogScale (β - 1) := by
  have hb := isBigO_mul_real_powers (powerIntervalSpan_isBigO hβ) (nat_floor_rpow_inv_isBigO hδ)
  have hb' : (fun x : ℝ => (powerIntervalSpan β x : ℝ) / (⌊x ^ δ⌋₊ : ℝ)) =O[atTop]
      (fun x : ℝ => x ^ (β - 1 - δ)) := by
    simpa only [mul_one_div, sub_eq_add_neg] using hb
  exact hb'.trans_isLittleO (power_isLittleO_powerLogScale _ _ (by linarith))

theorem integer_quotient_ratio_isBigO {β : ℝ} (hβ : 1 ≤ β) (α : ℝ) :
    (fun x : ℝ => (powerIntervalSpan β x : ℝ) / (⌈x ^ α⌉₊ : ℝ)) =O[atTop]
      (fun x : ℝ => x ^ (β - 1 - α)) := by
  simpa only [mul_one_div, sub_eq_add_neg] using
    isBigO_mul_real_powers (powerIntervalSpan_isBigO hβ) (nat_ceil_rpow_inv_isBigO α)

theorem integer_log_term_isLittleO {β α : ℝ} (hβ : 1 ≤ β) (hα : 0 < α) (h : ℕ) :
    (fun x : ℝ => ((powerIntervalSpan β x : ℝ) / (⌈x ^ α⌉₊ : ℝ)) *
      (1 + Real.log ((powerIntervalShiftedTop β h x : ℝ) + 1))) =o[atTop]
      powerLogScale (β - 1) := by
  exact ((integer_quotient_ratio_isBigO hβ α).mul (powerInterval_log_isBigO (by linarith) h)).trans_isLittleO
    (power_mul_one_add_log_isLittleO _ _ (by linarith))

theorem integer_large_square_term_isLittleO {β α : ℝ} (hβ : 0 ≤ β) (hα : 1 / 2 < α) (h : ℕ) :
    (fun x : ℝ => (powerIntervalShiftedTop β h x : ℝ) / (⌈x ^ α⌉₊ : ℝ) ^ 2) =o[atTop]
      powerLogScale (β - 1) := by
  have hi := isBigO_mul_real_powers (nat_ceil_rpow_inv_isBigO α) (nat_ceil_rpow_inv_isBigO α)
  have hb := isBigO_mul_real_powers (powerIntervalShiftedTop_isBigO hβ h) hi
  have hb' : (fun x : ℝ => (powerIntervalShiftedTop β h x : ℝ) / (⌈x ^ α⌉₊ : ℝ) ^ 2) =O[atTop]
      (fun x : ℝ => x ^ (β - 2 * α)) := by
    have he : β + (-α + -α) = β - 2 * α := by ring
    simpa only [he, ← mul_assoc, mul_one_div, div_div, pow_two] using hb
  exact hb'.trans_isLittleO (power_isLittleO_powerLogScale _ _ (by linarith))

/-- The actual rounded interval parameters in the finite four-term bound. -/
def millsIntegerDeletionBound (β δ α : ℝ) (h : ℕ) (x : ℝ) : ℝ :=
  (powerIntervalSpan β x : ℝ) / (⌊x ^ δ⌋₊ : ℝ) + (⌈x ^ α⌉₊ : ℝ) +
    ((powerIntervalSpan β x : ℝ) / (⌈x ^ α⌉₊ : ℝ)) *
      (1 + Real.log ((powerIntervalShiftedTop β h x : ℝ) + 1)) +
    (powerIntervalShiftedTop β h x : ℝ) / (⌈x ^ α⌉₊ : ℝ) ^ 2

theorem millsIntegerDeletionBound_isLittleO {β δ α : ℝ} (hδ : 0 < δ)
    (hα : 1 / 2 < α ∧ α < β - 1) (h : ℕ) :
    millsIntegerDeletionBound β δ α h =o[atTop] powerLogScale (β - 1) := by
  have hβ : 1 ≤ β := by linarith [hα.1, hα.2]
  have hapos : 0 < α := by linarith [hα.1]
  have hq := (nat_ceil_rpow_isBigO hapos).trans_isLittleO
    (power_isLittleO_powerLogScale α (β - 1) hα.2)
  exact (((integer_rough_term_isLittleO hβ hδ).add hq).add
    (integer_log_term_isLittleO hβ hapos h)).add
    (integer_large_square_term_isLittleO (by linarith) hα.1 h)

theorem millsIntegerDeletionBound_balanced_isLittleO {β δ : ℝ}
    (hβ : 3 / 2 < β) (hδ : 0 < δ) (h : ℕ) :
    millsIntegerDeletionBound β δ (β / 3) h =o[atTop] powerLogScale (β - 1) := by
  exact millsIntegerDeletionBound_isLittleO hδ (by constructor <;> linarith) h

end
end TwinJacobsthal
