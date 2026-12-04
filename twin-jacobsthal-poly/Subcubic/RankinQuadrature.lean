import Subcubic.RiemannBounds
import Mathlib.Data.Complex.ExponentialBounds

/-! Rational Taylor majorants and directional quadrature for the Rankin integral. -/
namespace Subcubic
open Set MeasureTheory
open scoped BigOperators

noncomputable def rankinExpQuarterUpper (t : ℝ) : ℝ :=
  (∑ j ∈ Finset.range 12, (t/4)^j/(j.factorial : ℝ)) +
    (t/4)^12*13/((Nat.factorial 12 : ℝ)*12)

noncomputable def rankinExpUpper (t : ℝ) : ℝ := (rankinExpQuarterUpper t)^4

theorem rankinExpQuarterUpper_bound {t : ℝ} (ht : 0 ≤ t) (ht4 : t ≤ 4) :
    Real.exp (t/4) ≤ rankinExpQuarterUpper t := by
  have ha : |t/4| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h := (abs_le.mp (Real.exp_bound ha (show 0 < 12 by norm_num))).2
  rw [abs_of_nonneg (by linarith : 0 ≤ t/4)] at h
  norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h
  rw [← mul_div_assoc] at h
  dsimp [rankinExpQuarterUpper]
  linarith only [h]

theorem rankinExpUpper_bound {t : ℝ} (ht : 0 ≤ t) (ht4 : t ≤ 4) :
    Real.exp t ≤ rankinExpUpper t := by
  have he : Real.exp t = (Real.exp (t/4))^4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (rankinExpQuarterUpper_bound ht ht4) 4

def rankinExpUpperQ (t : ℚ) : ℚ :=
  ((∑ j ∈ Finset.range 12, (t/4)^j/(j.factorial : ℚ)) +
    (t/4)^12*13/((Nat.factorial 12 : ℚ)*12))^4

theorem rankinExpUpperQ_cast (t : ℚ) : (rankinExpUpperQ t : ℝ) = rankinExpUpper t := by
  unfold rankinExpUpperQ rankinExpUpper rankinExpQuarterUpper
  push_cast
  rfl

theorem rankinExpUpper_le_of_rat {t E : ℚ} (h : rankinExpUpperQ t ≤ E) :
    rankinExpUpper (t : ℝ) ≤ (E : ℝ) := by
  rw [← rankinExpUpperQ_cast]
  exact Rat.cast_le.mpr h

noncomputable def rankinKernel (v : ℝ) : ℝ := Real.exp (v/5)/v

theorem rankinKernel_hasDerivAt {v : ℝ} (hv : 0 < v) :
    HasDerivAt rankinKernel (Real.exp (v/5)*(v/5-1)/v^2) v := by
  convert (((hasDerivAt_id v).div_const 5).exp).div (hasDerivAt_id v) hv.ne' using 1
  dsimp [rankinKernel]
  ring

theorem rankinKernel_continuousOn {a b : ℝ} (ha : 0 < a) :
    ContinuousOn rankinKernel (Icc a b) := by
  exact ((Real.continuous_exp.comp (continuous_id.div_const 5)).continuousOn).div
    continuousOn_id (fun v hv => (ha.trans_le hv.1).ne')

theorem rankinKernel_strictMono : StrictMonoOn rankinKernel (Ioi 5) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 5)
  · intro v hv
    exact (rankinKernel_hasDerivAt (by linarith [mem_Ioi.mp hv])).continuousAt.continuousWithinAt
  · intro v hv
    have hv5 : 5 < v := interior_subset hv
    rw [(rankinKernel_hasDerivAt (by linarith : 0 < v)).deriv]
    exact div_pos (mul_pos (Real.exp_pos _) (by linarith)) (sq_pos_of_pos (by linarith))

def rankinCellUpperQ (a δ : ℚ) (j : ℕ) : ℚ :=
  let v := a+(j+1)*δ
  δ*rankinExpUpperQ (v/5)/v

noncomputable def rankinCellSum (a δ : ℚ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (rankinCellUpperQ a δ j : ℝ)

theorem rankinCellUpperQ_cast (a δ : ℚ) (j : ℕ) :
    (rankinCellUpperQ a δ j : ℝ) =
      δ*rankinExpUpper (gridPoint a δ (j+1)/5)/gridPoint a δ (j+1) := by
  unfold rankinCellUpperQ
  push_cast
  rw [rankinExpUpperQ_cast]
  simp [gridPoint]

theorem rankinCellSum_step {a δ : ℚ} {n u v : ℕ}
    (hu : rankinCellSum a δ n ≤ (u : ℝ)/10^10)
    (hv : rankinCellUpperQ a δ n ≤ (v : ℚ)/10^10) :
    rankinCellSum a δ (n+1) ≤ ((u+v : ℕ) : ℝ)/10^10 := by
  have hvR : (rankinCellUpperQ a δ n : ℝ) ≤ (v : ℝ)/10^10 := by
    have h : (rankinCellUpperQ a δ n : ℝ) ≤ (((v : ℚ)/10^10 : ℚ) : ℝ) :=
      Rat.cast_le.mpr hv
    push_cast at h
    exact h
  simp only [rankinCellSum, Finset.sum_range_succ] at hu ⊢
  push_cast
  linarith only [hu, hvR]

theorem rankin_integral_grid_upper {a δ : ℚ} {n : ℕ}
    (ha : (5 : ℝ) < a) (hδ : (0 : ℝ) < δ) (hn : 0 < n)
    (hend : gridPoint a δ n ≤ 20) :
    (∫ v in (a : ℝ)..gridPoint a δ n, rankinKernel v) < rankinCellSum a δ n := by
  have hc := rankinKernel_continuousOn (b := gridPoint a δ n) (by linarith : (0 : ℝ) < a)
  have hm := rankinKernel_strictMono.mono (show Icc (a : ℝ) (gridPoint a δ n) ⊆ Ioi 5 from
    fun v hv => ha.trans_le hv.1)
  apply (increasing_grid_enclosure hn hδ hc hm).2.trans_le
  apply Finset.sum_le_sum
  intro j hj
  have hb := gridPoint_cell_mem hδ.le (Finset.mem_range.mp hj)
    (show gridPoint (a : ℝ) δ (j+1) ∈ Icc (gridPoint a δ j) (gridPoint a δ (j+1)) from
      ⟨by dsimp [gridPoint]; push_cast; nlinarith, le_rfl⟩)
  have hv : 0 < gridPoint (a : ℝ) δ (j+1) := lt_of_lt_of_le (by linarith : (0 : ℝ) < a) hb.1
  rw [rankinCellUpperQ_cast]
  dsimp [rankinKernel]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rankinExpUpper_bound (by positivity)
      (by linarith [hb.2.trans hend])) hδ.le) hv.le

end Subcubic
