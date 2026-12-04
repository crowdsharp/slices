import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The smooth piecewise Phi factor in the E0=1 wheel estimate. -/
namespace Subcubic
namespace Wheel210
open Set Filter
open scoped Topology

noncomputable def quotientPhi (u : ℝ) : ℝ :=
  if u ≤ 1 then u else 2*u-1-u*Real.log u

theorem quotientPhi_eq_self {u : ℝ} (hu : u ≤ 1) : quotientPhi u = u := by
  simp only [quotientPhi, if_pos hu]

theorem quotientPhi_eq_upper {u : ℝ} (hu : 1 ≤ u) :
    quotientPhi u = 2*u-1-u*Real.log u := by
  by_cases h : u ≤ 1
  · have : u = 1 := le_antisymm h hu
    norm_num [quotientPhi, this]
  · simp only [quotientPhi, if_neg h]

theorem quotientPhi_one : quotientPhi 1 = 1 := by
  exact quotientPhi_eq_self le_rfl

theorem quotientPhi_two : quotientPhi 2 = 3-2*Real.log 2 := by
  rw [quotientPhi_eq_upper (by norm_num : (1 : ℝ) ≤ 2)]
  ring

theorem hasDerivAt_quotientPhi_upper {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v : ℝ => 2*v-1-v*Real.log v) (1-Real.log u) u := by
  convert (((hasDerivAt_id u).const_mul 2).sub_const 1).sub
    ((hasDerivAt_id u).mul (Real.hasDerivAt_log hu.ne')) using 1
  field_simp [hu.ne']
  ring

theorem hasDerivAt_quotientPhi_one : HasDerivAt quotientPhi 1 1 := by
  have hl : HasDerivWithinAt quotientPhi 1 (Iic 1) 1 :=
    (hasDerivAt_id (1 : ℝ)).hasDerivWithinAt.congr
      (fun u hu => quotientPhi_eq_self hu) quotientPhi_one
  have hr : HasDerivWithinAt quotientPhi 1 (Ici 1) 1 := by
    have h := hasDerivAt_quotientPhi_upper (by norm_num : (0 : ℝ) < 1)
    simp only [Real.log_one, sub_zero] at h
    exact h.hasDerivWithinAt.congr (fun u hu => quotientPhi_eq_upper hu)
      (by norm_num [quotientPhi_one])
  have h := hl.union hr
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h

theorem hasDerivAt_quotientPhi {u : ℝ} (hu : 0 < u) :
    HasDerivAt quotientPhi (min 1 (1-Real.log u)) u := by
  rcases lt_trichotomy u 1 with h | rfl | h
  · have hl : Real.log u ≤ 0 := Real.log_nonpos hu.le h.le
    rw [min_eq_left (by linarith : (1 : ℝ) ≤ 1-Real.log u)]
    apply (hasDerivAt_id u).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with v hv
    exact quotientPhi_eq_self hv.le
  · simpa using hasDerivAt_quotientPhi_one
  · have hl : 0 ≤ Real.log u := Real.log_nonneg h.le
    rw [min_eq_right (by linarith : 1-Real.log u ≤ (1 : ℝ))]
    apply (hasDerivAt_quotientPhi_upper hu).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with v hv
    exact quotientPhi_eq_upper hv.le

theorem quotientPhi_continuousOn : ContinuousOn quotientPhi (Ioi 0) := by
  intro u hu
  exact (hasDerivAt_quotientPhi hu).continuousAt.continuousWithinAt

theorem quotientPhi_derivative_continuousOn :
    ContinuousOn (fun u : ℝ => min 1 (1-Real.log u)) (Ioi 0) := by
  intro u hu
  have h : ContinuousAt (fun v : ℝ => min 1 (1-Real.log v)) u :=
    continuousAt_const.min (continuousAt_const.sub (Real.continuousAt_log (ne_of_gt hu)))
  exact h.continuousWithinAt

theorem quotientPhi_derivative_pos {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 2) :
    0 < min 1 (1-Real.log u) := by
  have hl := (Real.log_le_log hu.1 hu.2).trans_lt
    (Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num))
  apply lt_min (by norm_num)
  linarith

theorem quotientPhi_strictMonoOn : StrictMonoOn quotientPhi (Ioc (0 : ℝ) 2) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc 0 2)
    (quotientPhi_continuousOn.mono (fun _ h => h.1))
  intro u hu
  have hum := interior_subset hu
  rw [(hasDerivAt_quotientPhi hum.1).deriv]
  exact quotientPhi_derivative_pos hum

theorem quotientPhi_pos {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 2) : 0 < quotientPhi u := by
  by_cases h : u ≤ 1
  · rw [quotientPhi_eq_self h]
    exact hu.1
  · have hp := quotientPhi_strictMonoOn (by norm_num : (1 : ℝ) ∈ Ioc (0 : ℝ) 2)
      hu (lt_of_not_ge h)
    rw [quotientPhi_one] at hp
    linarith

theorem quotientPhi_le_self {u : ℝ} (hu : 0 < u) : quotientPhi u ≤ u := by
  by_cases h : u ≤ 1
  · rw [quotientPhi_eq_self h]
  · rw [quotientPhi_eq_upper (le_of_not_ge h)]
    have hl := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hu) hu.le
    have hi : u*u⁻¹ = 1 := mul_inv_cancel₀ hu.ne'
    nlinarith

end Wheel210
end Subcubic
