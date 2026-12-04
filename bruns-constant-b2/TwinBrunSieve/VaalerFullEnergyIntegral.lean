import TwinBrunSieve.VaalerEndpointLimits
import Mathlib.Topology.Order.ExtendFrom

/-! Continuous endpoint completion and the full energy-integral folding law.
The endpoint singularities are resolved by proved limits, not by assigning
arbitrary endpoint values and asserting continuity. -/
namespace TwinBrunSieve
open Set MeasureTheory Filter Topology

/-- Finite endpoint limits upgrade interior continuity to real integrability. -/
theorem intervalIntegrable_of_finite_interior_limits {f : ℝ → ℝ} {a b la lb : ℝ}
    (hab : a < b) (hc : ContinuousOn f (Ioo a b))
    (ha : Tendsto f (𝓝[>] a) (𝓝 la)) (hb : Tendsto f (𝓝[<] b) (𝓝 lb)) :
    IntervalIntegrable f volume a b := by
  have he := continuousOn_Icc_extendFrom_Ioo hab.ne hc ha hb
  have hi : IntervalIntegrable (extendFrom (Ioo a b) f) volume a b :=
    he.intervalIntegrable_of_Icc hab.le
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le] at hi ⊢
  exact hi.congr_fun (extendFrom_extends hc) measurableSet_Ioo

/-- The intended continuous profile, completed at both endpoints. -/
noncomputable def vaalerJhatContinuous : ℝ → ℝ :=
  extendFrom (Ioo 0 1) vaalerJhatCore

theorem vaalerJhatContinuous_continuousOn :
    ContinuousOn vaalerJhatContinuous (Icc 0 1) :=
  continuousOn_Icc_extendFrom_Ioo (by norm_num) vaalerJhatCore_continuousOn
    vaalerJhatCore_tendsto_zero vaalerJhatCore_tendsto_one

theorem vaalerJhatContinuous_eq {v : ℝ} (hv : v ∈ Ioo 0 1) :
    vaalerJhatContinuous v = vaalerJhatCore v :=
  extendFrom_extends vaalerJhatCore_continuousOn v hv

theorem vaalerJhatContinuous_zero : vaalerJhatContinuous 0 = 1 :=
  eq_lim_at_left_extendFrom_Ioo zero_lt_one vaalerJhatCore_tendsto_zero

theorem vaalerJhatContinuous_one : vaalerJhatContinuous 1 = 0 :=
  eq_lim_at_right_extendFrom_Ioo zero_lt_one vaalerJhatCore_tendsto_one

/-- Integrability of the actual raw energy formula, including both endpoints. -/
theorem vaalerEnergyIntegrand_full_intervalIntegrable :
    IntervalIntegrable vaalerEnergyIntegrand volume 0 1 :=
  intervalIntegrable_of_finite_interior_limits zero_lt_one vaalerEnergyIntegrand_continuousOn
    vaalerEnergyIntegrand_tendsto_zero vaalerEnergyIntegrand_tendsto_one

theorem vaalerFoldedIntegrand_full_intervalIntegrable :
    IntervalIntegrable vaalerFoldedIntegrand volume 0 1 :=
  intervalIntegrable_of_finite_interior_limits zero_lt_one vaalerFoldedIntegrand_continuousOn
    vaalerFoldedIntegrand_tendsto_zero vaalerFoldedIntegrand_tendsto_one

/-- The complete interval folds with no epsilon cutoff and no extra premise. -/
theorem vaalerEnergyIntegral_full_fold :
    (∫ v in (0 : ℝ)..1, vaalerEnergyIntegrand v) =
      ∫ v in (0 : ℝ)..(1/2 : ℝ), vaalerFoldedIntegrand v := by
  have hsplit := (IntervalIntegrable.trans_iff (by norm_num : (1/2 : ℝ) ∈ uIcc 0 1)).mp
    vaalerEnergyIntegrand_full_intervalIntegrable
  have hl := hsplit.1
  have hr := hsplit.2
  have hrc : IntervalIntegrable (fun v => vaalerEnergyIntegrand (1-v)) volume 0 (1/2) := by
    convert hr.symm.comp_sub_left 1 using 1 <;> norm_num
  have he : (∫ v in (0 : ℝ)..(1/2 : ℝ), vaalerEnergyIntegrand (1-v)) =
      ∫ v in (1/2 : ℝ)..1, vaalerEnergyIntegrand v := by
    rw [intervalIntegral.integral_comp_sub_left]
    norm_num
  calc
    _ = (∫ v in (0 : ℝ)..(1/2 : ℝ), vaalerEnergyIntegrand v)+
        ∫ v in (1/2 : ℝ)..1, vaalerEnergyIntegrand v :=
      (intervalIntegral.integral_add_adjacent_intervals hl hr).symm
    _ = (∫ v in (0 : ℝ)..(1/2 : ℝ), vaalerEnergyIntegrand v)+
        ∫ v in (0 : ℝ)..(1/2 : ℝ), vaalerEnergyIntegrand (1-v) := by rw [he]
    _ = _ := by
      rw [← intervalIntegral.integral_add hl hrc]
      apply intervalIntegral.integral_congr
      intro v _
      exact (vaalerFoldedIntegrand_eq v).symm

/-- The unfolded integrand with the actual derivative is integrable as well. -/
theorem vaalerActualEnergyIntegrand_full_intervalIntegrable :
    IntervalIntegrable (fun v => deriv vaalerJhatCore v*vaalerJhatCore v/v) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le (show (0 : ℝ) ≤ 1 by norm_num)).mp
    vaalerEnergyIntegrand_full_intervalIntegrable
  apply hi.congr_fun _ measurableSet_Ioo
  intro v hv
  dsimp only
  rw [vaalerJhatCore_deriv hv]
  rfl

/-- Full-interval folding with the actual derivative, without endpoint assumptions. -/
theorem vaalerEnergyIntegral_full_deriv_fold :
    (∫ v in (0 : ℝ)..1, deriv vaalerJhatCore v*vaalerJhatCore v/v) =
      ∫ v in (0 : ℝ)..(1/2 : ℝ), deriv vaalerJhatCore v*
        (vaalerJhatCore v/v+(1-vaalerJhatCore v)/(1-v)) := by
  have hne : ∀ᵐ v : ℝ ∂volume, v ≠ 1 := by
    rw [ae_iff]
    simp
  calc
    _ = ∫ v in (0 : ℝ)..1, vaalerEnergyIntegrand v := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hne] with v hvne
      intro hv
      simp only [uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num), mem_Ioc] at hv
      rw [vaalerJhatCore_deriv ⟨hv.1,lt_of_le_of_ne hv.2 hvne⟩]
      rfl
    _ = ∫ v in (0 : ℝ)..(1/2 : ℝ), vaalerFoldedIntegrand v := vaalerEnergyIntegral_full_fold
    _ = _ := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [] with v
      intro hv
      simp only [uIoc_of_le (show (0 : ℝ) ≤ 1/2 by norm_num), mem_Ioc] at hv
      rw [vaalerJhatCore_deriv ⟨hv.1,by linarith [hv.2]⟩]
      rfl

/-- The explicit energy constant; no numerical enclosure is built into its definition. -/
noncomputable def vaalerEnergyConstant : ℝ :=
  4/3+(2/Real.pi^2)*(∫ v in (0 : ℝ)..(1/2 : ℝ), vaalerFoldedIntegrand v)

/-- Folding gives an equivalent, integrable unfolded representation of the constant. -/
theorem vaalerEnergyConstant_unfolded :
    vaalerEnergyConstant = 4/3+(2/Real.pi^2)*(∫ v in (0 : ℝ)..1, vaalerEnergyIntegrand v) := by
  rw [vaalerEnergyConstant, vaalerEnergyIntegral_full_fold]

/-- The left endpoint limit supplies the upper bound throughout the interior. -/
theorem vaalerJhatCore_le_one {v : ℝ} (hv : v ∈ Ioo 0 1) : vaalerJhatCore v ≤ 1 := by
  apply ge_of_tendsto vaalerJhatCore_tendsto_zero
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hv.1).filter_mono nhdsWithin_le_nhds] with u hu huv
  exact (vaalerJhatCore_strictAntiOn ⟨hu,huv.trans hv.2⟩ hv huv).le

theorem vaalerJhatCore_lt_one {v : ℝ} (hv : v ∈ Ioo 0 1) : vaalerJhatCore v < 1 := by
  have hh : v/2 ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [hv.1,hv.2]
  exact (vaalerJhatCore_strictAntiOn hh hv (by linarith [hv.1])).trans_le (vaalerJhatCore_le_one hh)

/-- The frequency profile takes values strictly between zero and one. -/
theorem vaalerJhatCore_mem_Ioo {v : ℝ} (hv : v ∈ Ioo 0 1) :
    vaalerJhatCore v ∈ Ioo (0 : ℝ) 1 := by
  have hr := vaalerJhatCore_lt_one (show 1-v ∈ Ioo (0 : ℝ) 1 by constructor <;> linarith [hv.1,hv.2])
  rw [vaalerJhatCore_reflect] at hr
  exact ⟨by linarith, vaalerJhatCore_lt_one hv⟩

/-- The folded energy correction is strictly negative in the interior. -/
theorem vaalerFoldedIntegrand_neg {v : ℝ} (hv : v ∈ Ioo 0 1) :
    vaalerFoldedIntegrand v < 0 := by
  have hJ := vaalerJhatCore_mem_Ioo hv
  unfold vaalerFoldedIntegrand
  exact mul_neg_of_neg_of_pos (vaalerJhatSlope_neg hv)
    (add_pos (div_pos hJ.1 hv.1) (div_pos (sub_pos.mpr hJ.2) (sub_pos.mpr hv.2)))

end TwinBrunSieve
