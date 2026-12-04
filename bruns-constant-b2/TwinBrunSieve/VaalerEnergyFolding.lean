import TwinBrunSieve.VaalerProfile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Exact folding of the explicit energy integrand on closed intervals that
stay away from the singular endpoints. Endpoint passage and numerical
quadrature enclosures remain separate obligations. -/
namespace TwinBrunSieve
open Set MeasureTheory

noncomputable def vaalerEnergyIntegrand (v : ℝ) : ℝ :=
  vaalerJhatSlope v*vaalerJhatCore v/v

noncomputable def vaalerFoldedIntegrand (v : ℝ) : ℝ :=
  vaalerJhatSlope v*(vaalerJhatCore v/v+(1-vaalerJhatCore v)/(1-v))

/-- Exact reflection of the unfolded integrand. -/
theorem vaalerEnergyIntegrand_reflect (v : ℝ) :
    vaalerEnergyIntegrand (1-v) =
      vaalerJhatSlope v*(1-vaalerJhatCore v)/(1-v) := by
  simp only [vaalerEnergyIntegrand, vaalerJhatCore_reflect, vaalerJhatSlope_reflect]

/-- The displayed folded integrand is precisely the sum of both halves. -/
theorem vaalerFoldedIntegrand_eq (v : ℝ) :
    vaalerFoldedIntegrand v = vaalerEnergyIntegrand v+vaalerEnergyIntegrand (1-v) := by
  rw [vaalerEnergyIntegrand_reflect]
  unfold vaalerFoldedIntegrand vaalerEnergyIntegrand
  ring

theorem vaalerFoldedIntegrand_reflect (v : ℝ) :
    vaalerFoldedIntegrand (1-v) = vaalerFoldedIntegrand v := by
  rw [vaalerFoldedIntegrand_eq, vaalerFoldedIntegrand_eq]
  rw [show 1-(1-v) = v by ring]
  ring

theorem vaalerEnergyIntegrand_continuousOn :
    ContinuousOn vaalerEnergyIntegrand (Ioo 0 1) := by
  exact (vaalerJhatSlope_continuousOn.mul vaalerJhatCore_continuousOn).div
    continuousOn_id (fun v hv => ne_of_gt hv.1)

theorem vaalerFoldedIntegrand_continuousOn :
    ContinuousOn vaalerFoldedIntegrand (Ioo 0 1) := by
  have hr : ContinuousOn (fun v => vaalerEnergyIntegrand (1-v)) (Ioo (0 : ℝ) 1) :=
    vaalerEnergyIntegrand_continuousOn.comp
      (continuousOn_const.sub continuousOn_id) (by intro v hv; constructor <;> linarith [hv.1,hv.2])
  simpa only [← vaalerFoldedIntegrand_eq] using vaalerEnergyIntegrand_continuousOn.add hr

/-- Every closed interior interval is genuinely integrable. -/
theorem vaalerEnergyIntegrand_intervalIntegrable {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    IntervalIntegrable vaalerEnergyIntegrand volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  exact vaalerEnergyIntegrand_continuousOn.mono (by intro v hv; constructor <;> linarith [hv.1,hv.2])

theorem vaalerFoldedIntegrand_intervalIntegrable {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    IntervalIntegrable vaalerFoldedIntegrand volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  exact vaalerFoldedIntegrand_continuousOn.mono (by intro v hv; constructor <;> linarith [hv.1,hv.2])

/-- The interior symmetric truncation folds exactly, including epsilon=1/2. -/
theorem vaalerEnergyIntegral_fold {ε : ℝ} (hε : 0 < ε) (hhalf : ε ≤ 1/2) :
    (∫ v in ε..(1-ε), vaalerEnergyIntegrand v) =
      ∫ v in ε..(1/2 : ℝ), vaalerFoldedIntegrand v := by
  have hl := vaalerEnergyIntegrand_intervalIntegrable hε hhalf (by norm_num : (1/2 : ℝ) < 1)
  have hr := vaalerEnergyIntegrand_intervalIntegrable (by norm_num : (0 : ℝ) < 1/2)
    (by linarith : (1/2 : ℝ) ≤ 1-ε) (by linarith : 1-ε < 1)
  have hrc : IntervalIntegrable (fun v => vaalerEnergyIntegrand (1-v)) volume ε (1/2) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hhalf
    apply vaalerEnergyIntegrand_continuousOn.comp (continuousOn_const.sub continuousOn_id)
    intro v hv
    change 1-v ∈ Ioo (0 : ℝ) 1
    constructor <;> linarith [hv.1,hv.2]
  have he : (∫ v in ε..(1/2 : ℝ), vaalerEnergyIntegrand (1-v)) =
      ∫ v in (1/2 : ℝ)..(1-ε), vaalerEnergyIntegrand v := by
    rw [intervalIntegral.integral_comp_sub_left]
    norm_num
  calc
    (∫ v in ε..(1-ε), vaalerEnergyIntegrand v) =
      (∫ v in ε..(1/2 : ℝ), vaalerEnergyIntegrand v)+
        ∫ v in (1/2 : ℝ)..(1-ε), vaalerEnergyIntegrand v :=
      (intervalIntegral.integral_add_adjacent_intervals hl hr).symm
    _ = (∫ v in ε..(1/2 : ℝ), vaalerEnergyIntegrand v)+
        ∫ v in ε..(1/2 : ℝ), vaalerEnergyIntegrand (1-v) := by rw [he]
    _ = ∫ v in ε..(1/2 : ℝ), vaalerFoldedIntegrand v := by
      rw [← intervalIntegral.integral_add hl hrc]
      apply intervalIntegral.integral_congr
      intro v _
      exact (vaalerFoldedIntegrand_eq v).symm

/-- The same folding formula with the actual derivative displayed explicitly. -/
theorem vaalerEnergyIntegral_deriv_fold {ε : ℝ} (hε : 0 < ε) (hhalf : ε ≤ 1/2) :
    (∫ v in ε..(1-ε), deriv vaalerJhatCore v*vaalerJhatCore v/v) =
      ∫ v in ε..(1/2 : ℝ), deriv vaalerJhatCore v*
        (vaalerJhatCore v/v+(1-vaalerJhatCore v)/(1-v)) := by
  have hab : ε ≤ 1-ε := by linarith
  calc
    _ = ∫ v in ε..(1-ε), vaalerEnergyIntegrand v := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hab] at hv
      dsimp only
      rw [vaalerJhatCore_deriv (by constructor <;> linarith [hv.1,hv.2])]
      rfl
    _ = ∫ v in ε..(1/2 : ℝ), vaalerFoldedIntegrand v := vaalerEnergyIntegral_fold hε hhalf
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hhalf] at hv
      dsimp only
      rw [vaalerJhatCore_deriv (by constructor <;> linarith [hv.1,hv.2])]
      rfl

end TwinBrunSieve
