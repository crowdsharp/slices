import TwinBrunSieve.VaalerRatioAuxiliary

/-! Strict monotonicity and the corrected range of the derivative ratio.
Cauchy's mean-value theorem transfers the auxiliary derivative-ratio ordering
to the quotient whose endpoint limit was established in Pass36. -/
namespace TwinBrunSieve
open Set Filter Topology

noncomputable def vaalerSlopeRatio (v : ℝ) : ℝ :=
  vaalerSlopeNumerator v/vaalerRatioDenom v

theorem vaalerSlopeRatio_eq {v : ℝ} (hv : v ∈ Ioo 0 1) :
    vaalerSlopeRatio v = vaalerJhatSlope v/v := by
  rw [vaalerJhatSlope_eq_numerator hv]
  unfold vaalerSlopeRatio vaalerRatioDenom
  rw [div_div]
  congr 1
  ring

theorem vaalerSlopeRatio_hasDerivAt {v : ℝ} (hv : v ∈ Ioc 0 (1/2)) :
    HasDerivAt vaalerSlopeRatio
      (((-2*Real.pi^2*(1-2*v)*(Real.sin (Real.pi*v))^2)*vaalerRatioDenom v-
        vaalerSlopeNumerator v*vaalerRatioDenomSlope v)/(vaalerRatioDenom v)^2) v :=
  (vaalerSlopeNumerator_hasDerivAt v).div (vaalerRatioDenom_hasDerivAt v)
    (ne_of_gt (vaalerRatioDenom_pos hv))

/-- The mean-value point lies strictly below the target frequency. -/
theorem vaalerSlopeRatio_lt_aux {v : ℝ} (hv : v ∈ Ioc 0 (1/2)) :
    vaalerSlopeRatio v < vaalerAuxRatio v := by
  obtain ⟨c,hc,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope vaalerSlopeNumerator
    (fun u => -2*Real.pi^2*(1-2*u)*(Real.sin (Real.pi*u))^2) hv.1
    (fun u _ => (vaalerSlopeNumerator_hasDerivAt u).continuousAt.continuousWithinAt)
    (fun u _ => vaalerSlopeNumerator_hasDerivAt u)
    vaalerRatioDenom vaalerRatioDenomSlope
    (fun u _ => (vaalerRatioDenom_hasDerivAt u).continuousAt.continuousWithinAt)
    (fun u _ => vaalerRatioDenom_hasDerivAt u)
  have hc' : c ∈ Ioc (0 : ℝ) (1/2) := ⟨hc.1,hc.2.le.trans hv.2⟩
  have hn0 : vaalerSlopeNumerator 0 = 0 := by simp [vaalerSlopeNumerator]
  have hd0 : vaalerRatioDenom 0 = 0 := by simp [vaalerRatioDenom]
  rw [hn0,hd0,sub_zero,sub_zero] at he
  have hq : vaalerSlopeRatio v = vaalerAuxRatio c := by
    rw [vaalerAuxRatio_eq_derivative_ratio hc']
    unfold vaalerSlopeRatio
    apply (div_eq_div_iff (ne_of_gt (vaalerRatioDenom_pos hv))
      (ne_of_gt (vaalerRatioDenomSlope_pos hc'))).mpr
    nlinarith [he]
  rw [hq]
  exact vaalerAuxRatio_strictMonoOn hc' hv hc.2

theorem vaalerSlopeRatio_deriv_pos {v : ℝ} (hv : v ∈ Ioc 0 (1/2)) :
    0 < deriv vaalerSlopeRatio v := by
  rw [(vaalerSlopeRatio_hasDerivAt hv).deriv]
  have h := vaalerSlopeRatio_lt_aux hv
  rw [vaalerAuxRatio_eq_derivative_ratio hv] at h
  change vaalerSlopeNumerator v/vaalerRatioDenom v < _ at h
  have hm := (div_lt_div_iff₀ (vaalerRatioDenom_pos hv) (vaalerRatioDenomSlope_pos hv)).mp h
  exact div_pos (sub_pos.mpr (by nlinarith [hm])) (sq_pos_of_pos (vaalerRatioDenom_pos hv))

theorem vaalerSlopeRatio_strictMonoOn : StrictMonoOn vaalerSlopeRatio (Ioc 0 (1/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · exact fun v hv => (vaalerSlopeRatio_hasDerivAt hv).continuousAt.continuousWithinAt
  · intro v hv
    exact vaalerSlopeRatio_deriv_pos (interior_subset hv)

/-- The exact derivative formula divided by frequency is strictly increasing. -/
theorem vaalerJhatSlope_div_strictMonoOn :
    StrictMonoOn (fun v => vaalerJhatSlope v/v) (Ioc 0 (1/2)) := by
  intro a ha b hb hab
  dsimp only
  rw [← vaalerSlopeRatio_eq ⟨ha.1,by linarith [ha.2]⟩,
    ← vaalerSlopeRatio_eq ⟨hb.1,by linarith [hb.2]⟩]
  exact vaalerSlopeRatio_strictMonoOn ha hb hab

/-- The same strict monotonicity statement for Lean's actual derivative. -/
theorem vaalerJhatCore_deriv_div_strictMonoOn :
    StrictMonoOn (fun v => deriv vaalerJhatCore v/v) (Ioc 0 (1/2)) := by
  intro a ha b hb hab
  dsimp only
  rw [vaalerJhatCore_deriv ⟨ha.1,by linarith [ha.2]⟩,
    vaalerJhatCore_deriv ⟨hb.1,by linarith [hb.2]⟩]
  exact vaalerJhatSlope_div_strictMonoOn ha hb hab

theorem vaalerJhatSlope_div_lower {v : ℝ} (hv : v ∈ Ioc 0 (1/2)) :
    -2*Real.pi^2/3 ≤ vaalerJhatSlope v/v := by
  apply le_of_tendsto vaalerJhatSlope_div_tendsto_zero
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hv.1).filter_mono nhdsWithin_le_nhds] with u hu huv
  exact (vaalerJhatSlope_div_strictMonoOn ⟨hu,huv.le.trans hv.2⟩ hv huv).le

theorem vaalerJhatSlope_div_upper {v : ℝ} (hv : v ∈ Ioc 0 (1/2)) :
    vaalerJhatSlope v/v ≤ 2-Real.pi^2/2 := by
  have h := vaalerJhatSlope_div_strictMonoOn.monotoneOn hv (by norm_num : (1/2 : ℝ) ∈ Ioc 0 (1/2)) hv.2
  rw [vaalerJhatSlope_half] at h
  convert h using 1
  ring

/-- The manuscript range with its corrected upper endpoint, now fully proved. -/
theorem vaalerJhatCore_deriv_div_corrected_bounds {v : ℝ} (hv : v ∈ Ioc 0 (1/2)) :
    -2*Real.pi^2/3 ≤ deriv vaalerJhatCore v/v ∧
      deriv vaalerJhatCore v/v ≤ 2-Real.pi^2/2 := by
  rw [vaalerJhatCore_deriv ⟨hv.1,by linarith [hv.2]⟩]
  exact ⟨vaalerJhatSlope_div_lower hv,vaalerJhatSlope_div_upper hv⟩

end TwinBrunSieve
