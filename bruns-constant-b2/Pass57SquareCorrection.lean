import Pass56SidecarBootstrap

namespace TwinBrunSieve.Certificate57
open Set MeasureTheory Filter Topology
open Certificate48 Certificate49 Certificate50 Certificate51 Certificate53 Certificate54 Certificate55 Certificate56

noncomputable def squareCorrectionRaw (v : ℝ) : ℝ := (squareProfile v-1)/v^2
noncomputable def squarePrimitiveRaw (v : ℝ) : ℝ := (squareProfile v-1)/v

theorem squareProfileSlope_div_tendsto_zero :
    Tendsto (fun v : ℝ => squareProfileSlope v/v) (𝓝[>] 0) (𝓝 (-4*Real.pi^2/3)) := by
  have h := (vaalerEnergyIntegrand_tendsto_zero.const_mul 2)
  have hh : Tendsto (fun v : ℝ => 2*vaalerEnergyIntegrand v)
      (𝓝[>] 0) (𝓝 (-4*Real.pi^2/3)) := by convert h using 1; ring
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with v hv hv1
  exact (squareProfileSlope_div_eq ⟨hv,hv1⟩).symm

theorem squareProfile_tendsto_zero : Tendsto squareProfile (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun v : ℝ => (vaalerJhatCore v)^2) (𝓝[>] 0) (𝓝 1) := by
    simpa using vaalerJhatCore_tendsto_zero.pow 2
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with v hv hv1
  simp [squareProfile,vaalerJhatContinuous_eq ⟨hv,hv1⟩]

theorem squareCorrectionRaw_tendsto_zero :
    Tendsto squareCorrectionRaw (𝓝[>] 0) (𝓝 (-2*Real.pi^2/3)) := by
  have ht : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hd : ∀ᶠ v : ℝ in 𝓝[>] 0, HasDerivAt (fun u => squareProfile u-1) (squareProfileSlope v) v := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with v hv hv1
    exact (squareProfile_hasDerivAt ⟨hv,hv1⟩).sub_const 1
  have hg : ∀ v : ℝ, HasDerivAt (fun u : ℝ => u^2) (2*v) v := by
    intro v; convert (hasDerivAt_id v).pow 2 using 1 <;> simp
  have hn : ∀ᶠ v : ℝ in 𝓝[>] 0, 2*v ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact mul_ne_zero (by norm_num) (ne_of_gt hv)
  have hdiv : Tendsto (fun v : ℝ => squareProfileSlope v/(2*v))
      (𝓝[>] 0) (𝓝 (-2*Real.pi^2/3)) := by
    convert squareProfileSlope_div_tendsto_zero.div_const 2 using 1 <;> (try funext v) <;> ring
  exact HasDerivAt.lhopital_zero_nhdsGT hd (Eventually.of_forall hg) hn
    (by simpa using squareProfile_tendsto_zero.sub_const 1) (by simpa using ht.pow 2) hdiv

theorem squarePrimitiveRaw_tendsto_zero :
    Tendsto squarePrimitiveRaw (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h : Tendsto (fun v : ℝ => squareCorrectionRaw v*v) (𝓝[>] 0) (𝓝 0) := by
    simpa using squareCorrectionRaw_tendsto_zero.mul ht
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hn : v ≠ 0 := ne_of_gt hv
  unfold squarePrimitiveRaw squareCorrectionRaw
  field_simp
  <;> ring

theorem squareCorrectionRaw_continuousOn : ContinuousOn squareCorrectionRaw (Ioo 0 1) :=
  ((vaalerJhatContinuous_continuousOn.pow 2).mono Ioo_subset_Icc_self |>.sub continuousOn_const).div
    (continuousOn_id.pow 2) (by intro v hv; exact pow_ne_zero 2 (ne_of_gt hv.1))

theorem squarePrimitiveRaw_continuousOn : ContinuousOn squarePrimitiveRaw (Ioo 0 1) :=
  ((vaalerJhatContinuous_continuousOn.pow 2).mono Ioo_subset_Icc_self |>.sub continuousOn_const).div
    continuousOn_id (by intro v hv; exact ne_of_gt hv.1)

theorem squareProfile_tendsto_one : Tendsto squareProfile (𝓝[<] 1) (𝓝 0) := by
  have h : Tendsto (fun v : ℝ => (vaalerJhatCore v)^2) (𝓝[<] 1) (𝓝 0) := by
    simpa using vaalerJhatCore_tendsto_one.pow 2
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with v hv hv0
  simp [squareProfile,vaalerJhatContinuous_eq ⟨hv0,hv⟩]

theorem squareCorrectionRaw_tendsto_one :
    Tendsto squareCorrectionRaw (𝓝[<] 1) (𝓝 (-1)) := by
  have ht : Tendsto (fun v : ℝ => v) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa [squareCorrectionRaw] using (squareProfile_tendsto_one.sub_const 1).div (ht.pow 2) (by norm_num : (1 : ℝ)^2 ≠ 0)

theorem squarePrimitiveRaw_tendsto_one :
    Tendsto squarePrimitiveRaw (𝓝[<] 1) (𝓝 (-1)) := by
  have ht : Tendsto (fun v : ℝ => v) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa [squarePrimitiveRaw] using (squareProfile_tendsto_one.sub_const 1).div ht one_ne_zero

noncomputable def squareCorrection : ℝ → ℝ := extendFrom (Ioo 0 1) squareCorrectionRaw
noncomputable def squarePrimitive : ℝ → ℝ := extendFrom (Ioo 0 1) squarePrimitiveRaw

theorem squareCorrection_continuousOn : ContinuousOn squareCorrection (Icc 0 1) :=
  continuousOn_Icc_extendFrom_Ioo zero_ne_one squareCorrectionRaw_continuousOn
    squareCorrectionRaw_tendsto_zero squareCorrectionRaw_tendsto_one

theorem squarePrimitive_continuousOn : ContinuousOn squarePrimitive (Icc 0 1) :=
  continuousOn_Icc_extendFrom_Ioo zero_ne_one squarePrimitiveRaw_continuousOn
    squarePrimitiveRaw_tendsto_zero squarePrimitiveRaw_tendsto_one

theorem squareCorrection_eq {v : ℝ} (hv : v ∈ Ioo 0 1) :
    squareCorrection v = (squareProfile v-1)/v^2 :=
  extendFrom_extends squareCorrectionRaw_continuousOn v hv

theorem squarePrimitive_eq {v : ℝ} (hv : v ∈ Ioo 0 1) :
    squarePrimitive v = (squareProfile v-1)/v :=
  extendFrom_extends squarePrimitiveRaw_continuousOn v hv

theorem squareCorrection_endpoints : squareCorrection 0 = -2*Real.pi^2/3 ∧ squareCorrection 1 = -1 :=
  ⟨eq_lim_at_left_extendFrom_Ioo zero_lt_one squareCorrectionRaw_tendsto_zero,
   eq_lim_at_right_extendFrom_Ioo zero_lt_one squareCorrectionRaw_tendsto_one⟩

theorem squarePrimitive_endpoints : squarePrimitive 0 = 0 ∧ squarePrimitive 1 = -1 :=
  ⟨eq_lim_at_left_extendFrom_Ioo zero_lt_one squarePrimitiveRaw_tendsto_zero,
   eq_lim_at_right_extendFrom_Ioo zero_lt_one squarePrimitiveRaw_tendsto_one⟩

theorem squareCorrection_intervalIntegrable : IntervalIntegrable squareCorrection volume 0 1 :=
  squareCorrection_continuousOn.intervalIntegrable_of_Icc zero_le_one

theorem squarePrimitive_hasDerivAt {v : ℝ} (hv : v ∈ Ioo 0 1) :
    HasDerivAt squarePrimitive (squareProfileSlope v/v-squareCorrection v) v := by
  have hn : v ≠ 0 := ne_of_gt hv.1
  have h := ((squareProfile_hasDerivAt hv).sub_const 1).div (hasDerivAt_id v) hn
  have he : squarePrimitive =ᶠ[𝓝 v] (fun u => (squareProfile u-1)/u) := by
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with u hu
    exact squarePrimitive_eq hu
  convert h.congr_of_eventuallyEq he using 1
  rw [squareCorrection_eq hv]
  dsimp only [id_eq]
  field_simp
  <;> ring

/-- The singular-looking squared-profile correction has the certified constant as its mass. -/
theorem squareCorrection_integral :
    (∫ v in (0 : ℝ)..1, squareCorrection v) =
      1+Real.pi^2*(vaalerEnergyConstant-4/3) := by
  have hi := squareProfileSlope_div_intervalIntegrable.sub squareCorrection_intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    squarePrimitive_continuousOn (fun v hv => squarePrimitive_hasDerivAt hv) hi
  rw [intervalIntegral.integral_sub squareProfileSlope_div_intervalIntegrable
    squareCorrection_intervalIntegrable,squarePrimitive_endpoints.1,squarePrimitive_endpoints.2] at h
  have hc := vaalerEnergyConstant_squareProfile
  have hp : Real.pi^2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  field_simp at hc
  nlinarith

end TwinBrunSieve.Certificate57
