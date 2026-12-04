import Pass55EnergyParts

namespace TwinBrunSieve.Certificate55
open Set MeasureTheory Filter Topology
open Certificate48 Certificate49

noncomputable def mixedProfile (v : ℝ) : ℝ := (1-v)*vaalerJhatContinuous v
noncomputable def squareProfile (v : ℝ) : ℝ := (vaalerJhatContinuous v)^2
noncomputable def squareProfileSlope (v : ℝ) : ℝ :=
  2*vaalerJhatContinuous v*slopeContinuous v

theorem squareProfile_hasDerivAt {v : ℝ} (hv : v ∈ Ioo 0 1) :
    HasDerivAt squareProfile (squareProfileSlope v) v := by
  convert (profile_hasDerivAt_completed hv).pow 2 using 1
  dsimp only [squareProfileSlope]
  ring

theorem squareProfileSlope_continuousOn :
    ContinuousOn squareProfileSlope (Icc 0 1) :=
  (continuousOn_const.mul vaalerJhatContinuous_continuousOn).mul slopeContinuous_continuousOn

theorem squareProfile_endpoints : squareProfile 0 = 1 ∧ squareProfile 1 = 0 := by
  simp [squareProfile,vaalerJhatContinuous_zero,vaalerJhatContinuous_one]

theorem squareProfileSlope_endpoints : squareProfileSlope 0 = 0 ∧ squareProfileSlope 1 = 0 := by
  simp [squareProfileSlope,vaalerJhatContinuous_zero,vaalerJhatContinuous_one,
    slopeContinuous_zero,slopeContinuous_one]

theorem squareProfileSlope_div_eq {v : ℝ} (hv : v ∈ Ioo 0 1) :
    squareProfileSlope v/v = 2*vaalerEnergyIntegrand v := by
  rw [squareProfileSlope,vaalerJhatContinuous_eq hv,slopeContinuous_eq hv]
  unfold vaalerEnergyIntegrand
  ring

theorem squareProfileSlope_div_intervalIntegrable :
    IntervalIntegrable (fun v => squareProfileSlope v/v) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (vaalerEnergyIntegrand_full_intervalIntegrable.const_mul 2)
  apply hi.congr_fun _ measurableSet_Ioo
  intro v hv
  exact (squareProfileSlope_div_eq hv).symm

/-- The already certified constant is the derivative correction for the
squared profile appearing in the actual energy decomposition. -/
theorem vaalerEnergyConstant_squareProfile :
    vaalerEnergyConstant = 4/3+(1/Real.pi^2)*
      (∫ v in (0 : ℝ)..1, squareProfileSlope v/v) := by
  have he : (∫ v in (0 : ℝ)..1, squareProfileSlope v/v) =
      ∫ v in (0 : ℝ)..1, 2*vaalerEnergyIntegrand v := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ v : ℝ ∂volume, v ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [hne] with v hvne
    intro hv
    simp only [uIoc_of_le zero_le_one,mem_Ioc] at hv
    exact squareProfileSlope_div_eq ⟨hv.1,lt_of_le_of_ne hv.2 hvne⟩
  rw [he,intervalIntegral.integral_const_mul,vaalerEnergyConstant_unfolded]
  ring

end TwinBrunSieve.Certificate55
