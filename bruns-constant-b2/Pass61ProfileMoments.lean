import Pass60OscillatoryTail

namespace TwinBrunSieve.Certificate61
open Set MeasureTheory Filter Topology
open Certificate48 Certificate49 Certificate50 Certificate51 Certificate53 Certificate54 Certificate55 Certificate56 Certificate57 Certificate58 Certificate59 Certificate60

theorem profile_square_le_half_parabola {v : ℝ} (hv : v ∈ Icc 0 (1/2)) :
    (vaalerJhatContinuous v)^2 ≤ 1-3*v^2 := by
  rcases eq_or_lt_of_le hv.1 with hz|hz
  · subst v; simp [vaalerJhatContinuous_zero]
  have hq := squareCorrection_monotoneOn (show v ∈ Icc (0 : ℝ) 1 by constructor <;> linarith [hv.1,hv.2])
    (by norm_num : (1/2 : ℝ) ∈ Icc 0 1) hv.2
  rw [squareCorrection_half,squareCorrection_eq ⟨hz,by linarith [hv.2]⟩,squareProfile] at hq
  have h := (div_le_iff₀ (sq_pos_of_pos hz)).mp hq
  linarith

theorem profile_le_half_parabola {v : ℝ} (hv : v ∈ Icc 0 (1/2)) :
    vaalerJhatContinuous v ≤ 1-(3/2)*v^2 := by
  nlinarith [profile_square_le_half_parabola hv,sq_nonneg (vaalerJhatContinuous v-1)]

theorem profile_ge_half_left {v : ℝ} (hv : v ∈ Icc 0 (1/2)) :
    1/2 ≤ vaalerJhatContinuous v := by
  have h := profile_le_half_right (v := 1-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩
  rw [profile_reflect (show v ∈ Icc (0 : ℝ) 1 by constructor <;> linarith [hv.1,hv.2])] at h
  linarith

theorem folded_continuousOn {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1)) :
    ContinuousOn (fun v => f v+f (1-v)) (Icc 0 (1/2)) := by
  apply (hc.mono _).add (hc.comp (continuousOn_const.sub continuousOn_id) _)
  · intro v hv; constructor <;> linarith [hv.1,hv.2]
  · intro v hv
    change 1-v ∈ Icc (0 : ℝ) 1
    constructor <;> linarith [hv.1,hv.2]

/-- Reflection and the correction parabola improve the full squared-profile mass. -/
theorem profile_square_integral_le_129_320 :
    (∫ v in (0 : ℝ)..1, (vaalerJhatContinuous v)^2) ≤ 129/320 := by
  rw [unit_interval_fold (vaalerJhatContinuous_continuousOn.pow 2)]
  have hg : Continuous (fun v : ℝ => 1-3*v^2+(9/2)*v^4) := by fun_prop
  have h := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1/2)
    ((folded_continuousOn (vaalerJhatContinuous_continuousOn.pow 2)).intervalIntegrable_of_Icc (by norm_num))
    (hg.intervalIntegrable (μ := volume) 0 (1/2)) (by
      intro v hv
      have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1,by linarith [hv.2]⟩
      rw [profile_reflect hv']
      have hu := profile_le_half_parabola hv
      have hl := profile_ge_half_left hv
      have hmul := mul_nonneg (sub_nonneg.mpr hu)
        (show 0 ≤ (1-(3/2)*v^2)+vaalerJhatContinuous v-1 by linarith)
      nlinarith)
  have he : (∫ v in (0 : ℝ)..(1/2 : ℝ), 1-3*v^2+(9/2)*v^4) = 129/320 := by
    have hd (v : ℝ) : HasDerivAt (fun u : ℝ => u-u^3+(9/10)*u^5) (1-3*v^2+(9/2)*v^4) v := by
      convert ((hasDerivAt_id v).sub ((hasDerivAt_id v).pow 3)).add
        (((hasDerivAt_id v).pow 5).const_mul (9/10)) using 1 <;> dsimp only [id_eq] <;> ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
      (hg.intervalIntegrable (μ := volume) 0 (1/2))
    norm_num at hi ⊢ <;> exact hi
  exact h.trans_eq he

/-- The same parabola improves the triangle-weighted first moment. -/
theorem profile_triangle_integral_le_23_64 :
    (∫ v in (0 : ℝ)..1, (1-v)*vaalerJhatContinuous v) ≤ 23/64 := by
  rw [unit_interval_fold profile_triangle_continuousOn]
  have hg : Continuous (fun v : ℝ => 1-v-(3/2)*v^2+3*v^3) := by fun_prop
  have h := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1/2)
    ((folded_continuousOn profile_triangle_continuousOn).intervalIntegrable_of_Icc (by norm_num))
    (hg.intervalIntegrable (μ := volume) 0 (1/2)) (by
      intro v hv
      have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1,by linarith [hv.2]⟩
      rw [profile_reflect hv']
      have hmul := mul_le_mul_of_nonneg_left (profile_le_half_parabola hv)
        (show 0 ≤ 1-2*v by linarith [hv.2])
      nlinarith)
  have he : (∫ v in (0 : ℝ)..(1/2 : ℝ), 1-v-(3/2)*v^2+3*v^3) = 23/64 := by
    have hd (v : ℝ) : HasDerivAt (fun u : ℝ => u-u^2/2-u^3/2+(3/4)*u^4)
        (1-v-(3/2)*v^2+3*v^3) v := by
      convert (((hasDerivAt_id v).sub (((hasDerivAt_id v).pow 2).div_const 2)).sub
        (((hasDerivAt_id v).pow 3).div_const 2)).add (((hasDerivAt_id v).pow 4).const_mul (3/4)) using 1
      <;> dsimp only [id_eq] <;> ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
      (hg.intervalIntegrable (μ := volume) 0 (1/2))
    norm_num at hi ⊢ <;> exact hi
  exact h.trans_eq he

end TwinBrunSieve.Certificate61
