import JacobsthalFormal.MangoldtAsymptoticV224

/-! An explicit common envelope for the smoothed error on a multiplicative
neighborhood, including a proof that the envelope tends to zero. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter
open scoped Topology
noncomputable section

def mangoldtLocalEnvelope (x : ℝ) : ℝ :=
  smoothedMangoldtDecayCoefficient*(Real.log (2*x))^2*
    Real.exp (-Real.sqrt (Real.log (x/2))/(4000*zetaContourLinearConstant))

theorem mangoldtLocalEnvelope_nonneg (x : ℝ) : 0 ≤ mangoldtLocalEnvelope x := by
  have := smoothedMangoldtDecayCoefficient_pos
  unfold mangoldtLocalEnvelope
  positivity

theorem mangoldtLocalEnvelope_pos {x : ℝ} (hx : 2*Real.exp 1 ≤ x) :
    0 < mangoldtLocalEnvelope x := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hl : 0 < Real.log (2*x) := Real.log_pos (by linarith)
  have := smoothedMangoldtDecayCoefficient_pos
  unfold mangoldtLocalEnvelope
  positivity

/-- A uniform bound at every nearby real endpoint, not a monotonicity assumption on delta. -/
theorem smoothedMangoldtDecayBound_le_localEnvelope {x y : ℝ}
    (hx : 2*Real.exp 1 ≤ x) (hy0 : x/2 ≤ y) (hy1 : y ≤ 2*x) :
    smoothedMangoldtDecayBound y ≤ mangoldtLocalEnvelope x := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hx2 : 0 < x/2 := by have := Real.exp_pos 1; linarith
  have hypos : 0 < y := hx2.trans_le hy0
  have hyn : 1 ≤ y := by linarith
  have hl0 := Real.log_le_log hx2 hy0
  have hl1 := Real.log_le_log hypos hy1
  have hln : 0 ≤ Real.log y := Real.log_nonneg hyn
  have hsq : (Real.log y)^2 ≤ (Real.log (2*x))^2 := by nlinarith
  have hC : 0 < 4000*zetaContourLinearConstant := by
    have := zetaContourLinearConstant_ge_one
    positivity
  have hs := Real.sqrt_le_sqrt hl0
  have hexp : Real.exp (-Real.sqrt (Real.log y)/(4000*zetaContourLinearConstant)) ≤
      Real.exp (-Real.sqrt (Real.log (x/2))/(4000*zetaContourLinearConstant)) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (neg_le_neg hs) hC.le
  unfold smoothedMangoldtDecayBound mangoldtLocalEnvelope
  exact mul_le_mul (mul_le_mul_of_nonneg_left hsq smoothedMangoldtDecayCoefficient_pos.le) hexp
    (Real.exp_pos _).le (mul_nonneg smoothedMangoldtDecayCoefficient_pos.le (sq_nonneg _))

/-- The local envelope is controlled by a constant multiple of the established decay function. -/
theorem mangoldtLocalEnvelope_le_scaled_decay {x : ℝ} (hx : 2*Real.exp 1 ≤ x) :
    mangoldtLocalEnvelope x ≤ (1+Real.log 4)^2*smoothedMangoldtDecayBound (x/2) := by
  have hx2 : Real.exp 1 ≤ x/2 := by linarith
  have hx2p := (Real.exp_pos 1).trans_le hx2
  have hl : 1 ≤ Real.log (x/2) := by simpa using Real.log_le_log (Real.exp_pos 1) hx2
  have h4 : 0 ≤ Real.log (4:ℝ) := Real.log_nonneg (by norm_num)
  have he : Real.log (2*x) = Real.log 4+Real.log (x/2) := by
    rw [show 2*x = 4*(x/2) by ring, Real.log_mul (by norm_num) (ne_of_gt hx2p)]
  have hb : Real.log (2*x) ≤ (1+Real.log 4)*Real.log (x/2) := by
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hl h4]
  have hn : 0 ≤ Real.log (2*x) := by rw [he]; linarith
  have hs : (Real.log (2*x))^2 ≤ (1+Real.log 4)^2*(Real.log (x/2))^2 := by
    have hprod := mul_self_le_mul_self hn hb
    nlinarith only [hprod]
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs smoothedMangoldtDecayCoefficient_pos.le)
    (Real.exp_pos (-Real.sqrt (Real.log (x/2))/(4000*zetaContourLinearConstant))).le
  unfold mangoldtLocalEnvelope smoothedMangoldtDecayBound
  exact hm.trans_eq (by ring)

theorem mangoldtLocalEnvelope_tendsto_zero :
    Tendsto mangoldtLocalEnvelope atTop (𝓝 0) := by
  have hscale : Tendsto (fun x : ℝ => x/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have h := (smoothedMangoldtDecayBound_tendsto_zero.comp hscale).const_mul ((1+Real.log 4)^2)
  apply squeeze_zero' (Eventually.of_forall mangoldtLocalEnvelope_nonneg) _ (by simpa using h)
  filter_upwards [eventually_ge_atTop (2*Real.exp 1)] with x hx
  exact mangoldtLocalEnvelope_le_scaled_decay hx

end
end JacobsthalFormal
