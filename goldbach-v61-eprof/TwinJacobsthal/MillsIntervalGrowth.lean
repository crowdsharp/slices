import TwinJacobsthal.MillsEndpointTransfer
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Filter Topology Asymptotics
namespace TwinJacobsthal
noncomputable section

/-- The lower companion to the existing mean-value upper bound. -/
theorem power_interval_increment_lower {β x : ℝ} (hβ : 1 ≤ β) (hx : 0 ≤ x) :
    β * x ^ (β - 1) ≤ (x + 1) ^ β - x ^ β := by
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ => t ^ β) (fun t : ℝ => β * t ^ (β - 1))
    (show x < x + 1 by linarith)
    (Real.continuous_rpow_const (by linarith : 0 ≤ β)).continuousOn
    (fun _ _ => Real.hasDerivAt_rpow_const (Or.inr hβ))
  have hp := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hx hy.1.le (by linarith : 0 ≤ β - 1))
    (by linarith : 0 ≤ β)
  simpa only [add_sub_cancel_left, div_one] using hp.trans_eq he

/-- Uniform rounding-and-shift loss for the exact natural interval length.
Natural truncation at zero can only improve this lower bound. -/
theorem millsPairLength_lower {β x : ℝ} (hβ : 1 ≤ β) (hx : 0 ≤ x) (h : ℕ) :
    β * x ^ (β - 1) - (2 * h + 2) ≤ (millsPairLength β h x : ℝ) := by
  have hl : (millsIntervalFirst β x : ℝ) ≤ x ^ β + 1 := by
    unfold millsIntervalFirst
    push_cast
    linarith [Nat.floor_le (Real.rpow_nonneg hx β)]
  have hu : (x + 1) ^ β - 1 ≤ (millsIntervalStop β x : ℝ) := Nat.le_ceil _
  have hn : millsIntervalStop β x ≤ millsPairLength β h x +
      (millsIntervalFirst β x + 2 * h) := by
    unfold millsPairLength
    omega
  have hn' : (millsIntervalStop β x : ℝ) ≤ (millsPairLength β h x : ℝ) +
      ((millsIntervalFirst β x : ℝ) + 2 * h) := by exact_mod_cast hn
  linarith [power_interval_increment_lower hβ hx]

/-- After a fixed shift and integer rounding the interval retains a positive
fraction of the full power-gap scale. -/
theorem millsPairLength_eventually_lower {β : ℝ} (hβ : 1 < β) (h : ℕ) :
    ∀ᶠ x : ℝ in atTop, (β / 2) * x ^ (β - 1) ≤ (millsPairLength β h x : ℝ) := by
  have hg := (tendsto_rpow_atTop (by linarith : 0 < β - 1)).eventually
    (eventually_ge_atTop ((2 * h + 2) / (β / 2) : ℝ))
  filter_upwards [hg, eventually_ge_atTop (0 : ℝ)] with x hx hx0
  have hb : 2 * (h : ℝ) + 2 ≤ (β / 2) * x ^ (β - 1) := by
    exact (div_le_iff₀ (by linarith : 0 < β / 2)).mp hx |>.trans_eq (mul_comm _ _)
  linarith [millsPairLength_lower hβ.le hx0 h]

theorem millsPairLength_eventually_pos {β : ℝ} (hβ : 1 < β) (h : ℕ) :
    ∀ᶠ x : ℝ in atTop, 0 < millsPairLength β h x := by
  filter_upwards [millsPairLength_eventually_lower hβ h, eventually_gt_atTop (0 : ℝ)]
    with x hx hx0
  have hp : (0 : ℝ) < millsPairLength β h x :=
    (mul_pos (by linarith : 0 < β / 2) (Real.rpow_pos_of_pos hx0 _)).trans_le hx
  exact_mod_cast hp

end
end TwinJacobsthal
