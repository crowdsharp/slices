import Pass61ShortEnergy

namespace TwinBrunSieve.Certificate61
open Set MeasureTheory Filter Topology
open Certificate48 Certificate49 Certificate50 Certificate51 Certificate53 Certificate54 Certificate55 Certificate56 Certificate57 Certificate58 Certificate59 Certificate60

/-- A lower second moment is needed to retain the negative cubic mixed correction. -/
theorem profile_triangle_second_moment_ge :
    (7/240 : ℝ) ≤ ∫ v in (0 : ℝ)..1, v^2*((1-v)*vaalerJhatContinuous v) := by
  have hc : ContinuousOn (fun v : ℝ => v^2*((1-v)*vaalerJhatContinuous v)) (Icc 0 1) :=
    (continuousOn_id.pow 2).mul profile_triangle_continuousOn
  rw [unit_interval_fold hc]
  have hg : Continuous (fun v : ℝ => v^2+v^3/2-(9/2)*v^4+3*v^5) := by fun_prop
  have h := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1/2)
    (hg.intervalIntegrable (μ := volume) 0 (1/2))
    ((folded_continuousOn hc).intervalIntegrable_of_Icc (by norm_num)) (by
      intro v hv
      have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1,by linarith [hv.2]⟩
      rw [profile_reflect hv']
      have hm := mul_le_mul_of_nonneg_left (profile_le_half_parabola hv)
        (show 0 ≤ v*(1-v)*(1-2*v) from mul_nonneg (mul_nonneg hv.1 (by linarith [hv.2])) (by linarith [hv.2]))
      nlinarith)
  have he : (∫ v in (0 : ℝ)..(1/2 : ℝ), v^2+v^3/2-(9/2)*v^4+3*v^5) = 7/240 := by
    have hd (v : ℝ) : HasDerivAt (fun u : ℝ => u^3/3+u^4/8-(9/10)*u^5+u^6/2)
        (v^2+v^3/2-(9/2)*v^4+3*v^5) v := by
      convert (((((hasDerivAt_id v).pow 3).div_const 3).add (((hasDerivAt_id v).pow 4).div_const 8)).sub
        (((hasDerivAt_id v).pow 5).const_mul (9/10))).add (((hasDerivAt_id v).pow 6).div_const 2) using 1
      <;> dsimp only [id_eq] <;> ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
      (hg.intervalIntegrable (μ := volume) 0 (1/2))
    norm_num at hi ⊢ <;> exact hi
  linarith

/-- Reflection also halves the naive fourth-moment budget. -/
theorem profile_triangle_fourth_moment_le :
    (∫ v in (0 : ℝ)..1, v^4*((1-v)*vaalerJhatContinuous v)) ≤ 1/60 := by
  have hc : ContinuousOn (fun v : ℝ => v^4*((1-v)*vaalerJhatContinuous v)) (Icc 0 1) :=
    (continuousOn_id.pow 4).mul profile_triangle_continuousOn
  rw [unit_interval_fold hc]
  have hg : Continuous (fun v : ℝ => v/2-2*v^2+3*v^3-(3/2)*v^4) := by fun_prop
  have h := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1/2)
    ((folded_continuousOn hc).intervalIntegrable_of_Icc (by norm_num))
    (hg.intervalIntegrable (μ := volume) 0 (1/2)) (by
      intro v hv
      have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1,by linarith [hv.2]⟩
      rw [profile_reflect hv']
      have hp : v^3 ≤ (1-v)^3 := by gcongr <;> linarith [hv.1,hv.2]
      have hn : 0 ≤ v*(1-v)*((1-v)^3-v^3) :=
        mul_nonneg (mul_nonneg hv.1 (by linarith [hv.2])) (sub_nonneg.mpr hp)
      have hm := mul_le_mul_of_nonneg_left (profile_ge_half_left hv) hn
      nlinarith)
  have he : (∫ v in (0 : ℝ)..(1/2 : ℝ), v/2-2*v^2+3*v^3-(3/2)*v^4) = 1/60 := by
    have hd (v : ℝ) : HasDerivAt (fun u : ℝ => u^2/4-(2/3)*u^3+(3/4)*u^4-(3/10)*u^5)
        (v/2-2*v^2+3*v^3-(3/2)*v^4) v := by
      convert (((((hasDerivAt_id v).pow 2).div_const 4).sub (((hasDerivAt_id v).pow 3).const_mul (2/3))).add
        (((hasDerivAt_id v).pow 4).const_mul (3/4))).sub (((hasDerivAt_id v).pow 5).const_mul (3/10)) using 1
      <;> dsimp only [id_eq] <;> ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
      (hg.intervalIntegrable (μ := volume) 0 (1/2))
    norm_num at hi ⊢ <;> exact hi
  exact h.trans_eq he

end TwinBrunSieve.Certificate61
