import TwinJacobsthal.ContourPolynomialLimits

open Filter Topology Asymptotics
namespace TwinJacobsthal
noncomputable section

/-- The power divided by log squared used for the survivor-count scale. -/
def powerLogScale (b x : ℝ) : ℝ := x ^ b / (Real.log x)^2

theorem powerLogScale_pos (b : ℝ) {x : ℝ} (hx : 1 < x) : 0 < powerLogScale b x := by
  exact div_pos (Real.rpow_pos_of_pos (by linarith) b) (sq_pos_of_pos (Real.log_pos hx))

theorem powerLogScale_ratio (a b : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ a / powerLogScale b x = (Real.log x)^2 / x ^ (b - a) := by
  rw [powerLogScale, Real.rpow_sub hx]
  field_simp [(Real.rpow_pos_of_pos hx a).ne', (Real.rpow_pos_of_pos hx b).ne']
  ring

theorem power_isLittleO_powerLogScale (a b : ℝ) (hab : a < b) :
    (fun x : ℝ => x ^ a) =o[atTop] powerLogScale b := by
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact fun h => False.elim ((powerLogScale_pos b hx).ne' h)
  · have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (sub_pos.mpr hab)).tendsto_div_nhds_zero
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [powerLogScale_ratio a b hx]
    simp [Real.rpow_two]

theorem power_not_isLittleO_powerLogScale (a b : ℝ) (hba : b ≤ a) :
    ¬ (fun x : ℝ => x ^ a) =o[atTop] powerLogScale b := by
  intro h
  have hbound := h.bound (by norm_num : (0 : ℝ) < 1)
  have hlog : ∀ᶠ x : ℝ in atTop, 2 < Real.log x :=
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (2 : ℝ))
  obtain ⟨x, hx, hl, hb⟩ := ((eventually_gt_atTop (1 : ℝ)).and (hlog.and hbound)).exists
  have hxp : 0 < x := by linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le hx.le hba
  have hpos := Real.rpow_pos_of_pos hxp b
  have hs : 1 < (Real.log x)^2 := by nlinarith
  have hm : powerLogScale b x < x ^ b := by
    unfold powerLogScale
    apply (div_lt_iff₀ (by positivity : 0 < (Real.log x)^2)).mpr
    nlinarith [mul_lt_mul_of_pos_left hs hpos]
  simp only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hxp a),
    abs_of_pos (powerLogScale_pos b hx), one_mul] at hb
  linarith

/-- A strict exponent gap is both necessary and sufficient, even at equality. -/
theorem power_isLittleO_powerLogScale_iff (a b : ℝ) :
    ((fun x : ℝ => x ^ a) =o[atTop] powerLogScale b) ↔ a < b := by
  constructor
  · intro h
    by_contra hn
    exact power_not_isLittleO_powerLogScale a b (le_of_not_gt hn) h
  · exact power_isLittleO_powerLogScale a b

theorem powerLogScale_self_ratio (b : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ b / powerLogScale b x = (Real.log x)^2 := by
  rw [powerLogScale_ratio b b hx]
  simp

theorem powerAdd_isLittleO_powerLogScale_iff (a c b : ℝ) :
    ((fun x : ℝ => x ^ a + x ^ c) =o[atTop] powerLogScale b) ↔ a < b ∧ c < b := by
  constructor
  · intro h
    have ha : (fun x : ℝ => x ^ a) =o[atTop] powerLogScale b := by
      apply IsLittleO.of_bound
      intro ε hε
      filter_upwards [h.bound hε, eventually_gt_atTop (0 : ℝ)] with x he hx
      have hp := Real.rpow_pos_of_pos hx a
      have hq := Real.rpow_pos_of_pos hx c
      simp only [Real.norm_eq_abs, abs_of_pos hp, abs_of_pos (add_pos hp hq)] at he ⊢
      linarith
    have hc : (fun x : ℝ => x ^ c) =o[atTop] powerLogScale b := by
      apply IsLittleO.of_bound
      intro ε hε
      filter_upwards [h.bound hε, eventually_gt_atTop (0 : ℝ)] with x he hx
      have hp := Real.rpow_pos_of_pos hx a
      have hq := Real.rpow_pos_of_pos hx c
      simp only [Real.norm_eq_abs, abs_of_pos hq, abs_of_pos (add_pos hp hq)] at he ⊢
      linarith
    exact ⟨(power_isLittleO_powerLogScale_iff a b).mp ha,
      (power_isLittleO_powerLogScale_iff c b).mp hc⟩
  · rintro ⟨ha, hc⟩
    exact (power_isLittleO_powerLogScale a b ha).add (power_isLittleO_powerLogScale c b hc)

end
end TwinJacobsthal
