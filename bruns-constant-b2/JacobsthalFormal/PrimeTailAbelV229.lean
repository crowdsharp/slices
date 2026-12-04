import JacobsthalFormal.PrimeCountingNatBridgeV229

/-! Exact finite Stieltjes--Abel identity for the weighted prime tail.
All functions refer to the existing correction series and prime count.
The passage to an infinite interval and its numerical majorants are separate. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace JacobsthalFormal
open MeasureTheory intervalIntegral Filter Set
open scoped Topology BigOperators
noncomputable section

/-- Prime indicator, as a real weight for the general Abel identity. -/
def primeCountWeight (n : ℕ) : ℝ := if n.Prime then 1 else 0

def weightedPrimeTailFunction (t : ℝ) : ℝ := Real.log t/(t*(t-1))

def weightedPrimeTailKernel (t : ℝ) : ℝ :=
  ((2*t-1)*Real.log t-(t-1))/(t^2*(t-1)^2)

theorem primeCountingReal_eq_supportCumulative (x : ℝ) :
    primeCountingReal x = supportCumulative primeCountWeight x := by
  unfold primeCountingReal supportCumulative primeCountWeight
  rw [Finset.sum_filter]
  have he : Finset.range (⌊x⌋₊+1) = Finset.Icc 0 ⌊x⌋₊ := by
    ext n; simp only [Finset.mem_range, Finset.mem_Icc]; omega
  rw [he]

theorem weightedPrimeTailFunction_hasDeriv {t : ℝ} (ht : 1 < t) :
    HasDerivAt weightedPrimeTailFunction (-weightedPrimeTailKernel t) t := by
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t-1 ≠ 0 := by linarith
  have h := (Real.hasDerivAt_log ht0).div
    ((hasDerivAt_id t).mul ((hasDerivAt_id t).sub_const 1)) (mul_ne_zero ht0 ht1)
  convert h using 1
  dsimp [weightedPrimeTailFunction, weightedPrimeTailKernel]
  field_simp [ht0,ht1]
  ring

theorem weightedPrimeTailKernel_continuousOn {a b : ℝ} (ha : 1 < a) :
    ContinuousOn weightedPrimeTailKernel (Icc a b) := by
  have hl : ContinuousOn Real.log (Icc a b) := Real.continuousOn_log.mono
    (fun t ht => by show t ≠ 0; linarith [ht.1])
  exact (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).mul hl |>.sub
    (continuousOn_id.sub continuousOn_const)).div
    ((continuousOn_id.pow 2).mul ((continuousOn_id.sub continuousOn_const).pow 2))
    (fun t ht => mul_ne_zero (pow_ne_zero 2 (by linarith [ht.1]))
      (pow_ne_zero 2 (by linarith [ht.1])))

/-- The correction term and the prime-indicator weighted function are identical. -/
theorem mertensWeightedCorrection_eq_primeCountWeight (n : ℕ) :
    mertensWeightedCorrection n = weightedPrimeTailFunction n*primeCountWeight n := by
  unfold mertensWeightedCorrection weightedPrimeTailFunction primeCountWeight
  split_ifs <;> ring

/-- Exact finite identity with the count centered at the starting point. -/
theorem mertensWeightedCorrection_finite_abel {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, mertensWeightedCorrection p) =
      (primeCountingReal b-primeCountingReal a)*weightedPrimeTailFunction b +
        ∫ t in a..b, (primeCountingReal t-primeCountingReal a)*weightedPrimeTailKernel t := by
  have hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ weightedPrimeTailFunction t :=
    fun t ht => (weightedPrimeTailFunction_hasDeriv (ha.trans_le ht.1)).differentiableAt
  have hdf : ContinuousOn (deriv weightedPrimeTailFunction) (Icc a b) := by
    apply (weightedPrimeTailKernel_continuousOn ha).neg.congr
    intro t ht
    exact (weightedPrimeTailFunction_hasDeriv (ha.trans_le ht.1)).deriv
  have h := support_abel_error_identity primeCountWeight
    (f := weightedPrimeTailFunction) (G := fun _ => primeCountingReal a)
    (by linarith) hab hf (fun _ _ => differentiableAt_const _)
    hdf (by simpa [deriv_const'] using continuousOn_const)
  simp only [deriv_const', mul_zero, integral_zero, zero_add,
    ← primeCountingReal_eq_supportCumulative, sub_self, mul_zero, sub_zero] at h
  have hi : (∫ t in a..b, deriv weightedPrimeTailFunction t*
      (primeCountingReal t-primeCountingReal a)) =
      -(∫ t in a..b, (primeCountingReal t-primeCountingReal a)*weightedPrimeTailKernel t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    dsimp only
    rw [(weightedPrimeTailFunction_hasDeriv (ha.trans_le ht.1)).deriv]
    ring
  rw [hi] at h
  simp only [intervalIntegral.integral_zero, zero_add, sub_neg_eq_add] at h
  simp_rw [mertensWeightedCorrection_eq_primeCountWeight]
  convert h using 1 <;> ring

/-- Elementary upper kernel estimate used by the three-piece tail argument. -/
theorem weightedPrimeTailKernel_lt_log_majorant {t : ℝ} (ht : 1 < t) :
    weightedPrimeTailKernel t < 2*Real.log t/(t*(t-1)^2) := by
  have ht0 : 0 < t := by linarith
  have hm : 0 < t-1 := by linarith
  have hl : 0 < Real.log t := Real.log_pos ht
  have he : 2*Real.log t/(t*(t-1)^2)-weightedPrimeTailKernel t =
      (Real.log t+t-1)/(t^2*(t-1)^2) := by
    unfold weightedPrimeTailKernel
    field_simp [ht0.ne', hm.ne']
    ring
  have hpos : 0 < (Real.log t+t-1)/(t^2*(t-1)^2) := by
    apply div_pos <;> first | positivity | linarith
  exact sub_pos.mp (he.symm ▸ hpos)

/-- Positivity of the exact Abel kernel, on its full natural domain. -/
theorem weightedPrimeTailKernel_pos {t : ℝ} (ht : 1 < t) :
    0 < weightedPrimeTailKernel t := by
  have ht0 : 0 < t := by linarith
  have hm : 0 < t-1 := by linarith
  have hl : 0 < Real.log t := Real.log_pos ht
  have hlow := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos ht0) ht0.le
  have hi : t*t⁻¹=1 := mul_inv_cancel₀ ht0.ne'
  unfold weightedPrimeTailKernel
  apply div_pos
  · nlinarith [mul_pos hm hl]
  · positivity

/-- An elementary count bound for the vanishing endpoint term. -/
theorem primeCountingReal_le_self {x : ℝ} (hx : 0 ≤ x) : primeCountingReal x ≤ x := by
  have hsub : (Finset.range (⌊x⌋₊+1)).filter Nat.Prime ⊆ Finset.Ioc 0 ⌊x⌋₊ := by
    intro p hp
    obtain ⟨hpr,hp⟩ := Finset.mem_filter.mp hp
    have hn := Finset.mem_range.mp hpr
    exact Finset.mem_Ioc.mpr ⟨hp.pos, by omega⟩
  have hc := Finset.card_le_card hsub
  simp only [Nat.card_Ioc, Nat.sub_zero] at hc
  have he : primeCountingReal x = (((Finset.range (⌊x⌋₊+1)).filter Nat.Prime).card : ℝ) := by
    simp only [primeCountingReal, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [he]
  exact (show (((Finset.range (⌊x⌋₊+1)).filter Nat.Prime).card : ℝ) ≤ (⌊x⌋₊ : ℝ) by
    exact_mod_cast hc).trans (Nat.floor_le hx)

/-- The boundary term in finite Abel summation vanishes without any BT input. -/
theorem weightedPrimeTail_boundary_tendsto_zero (a : ℝ) :
    Tendsto (fun b : ℝ => (primeCountingReal b-primeCountingReal a)*weightedPrimeTailFunction b)
      atTop (𝓝 0) := by
  have hb : Tendsto (fun b : ℝ => Real.log b/(b-1)) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, sub_eq_add_neg] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 (by norm_num)
  apply squeeze_zero' ?_ ?_ hb
  · filter_upwards [eventually_ge_atTop (max 2 a)] with b hb
    have hb2 : (2 : ℝ) ≤ b := (le_max_left _ _).trans hb
    have hab : a ≤ b := (le_max_right _ _).trans hb
    have hb0 : 0 < b := by linarith
    have hbm : 0 < b-1 := by linarith
    exact mul_nonneg (sub_nonneg.mpr (primeCountingReal_mono hab))
      (div_nonneg (Real.log_nonneg (by linarith)) (by positivity))
  · filter_upwards [eventually_ge_atTop (max 2 a)] with b hb
    have hb2 : (2 : ℝ) ≤ b := (le_max_left _ _).trans hb
    have hb0 : 0 < b := by linarith
    have hbm : 0 < b-1 := by linarith
    have hc : primeCountingReal b-primeCountingReal a ≤ b := by
      linarith [primeCountingReal_le_self hb0.le, primeCountingReal_nonneg a]
    calc
      (primeCountingReal b-primeCountingReal a)*weightedPrimeTailFunction b ≤
          b*weightedPrimeTailFunction b := mul_le_mul_of_nonneg_right hc
            (div_nonneg (Real.log_nonneg (by linarith)) (by positivity))
      _ = Real.log b/(b-1) := by
        unfold weightedPrimeTailFunction
        field_simp [hb0.ne',hbm.ne']
        ring

end
end JacobsthalFormal
