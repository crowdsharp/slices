import TwinBrunSieve.DivisorErrorCells
import TwinBrunSieve.RationalLogCertificates

/-! A rational quadratic/exponential envelope for the 0 < x < 1 range.
The true Euler coefficient is substituted only after the envelope is proved. -/
namespace TwinBrunSieve
set_option maxHeartbeats 1000000

noncomputable def divisorSubunitQuadratic (y : ℝ) : ℝ :=
  y^2/2-(11544313/10^7)*y+47881/10^5
noncomputable def divisorSubunitEnvelope (y : ℝ) : ℝ :=
  divisorSubunitQuadratic y*Real.exp (-(2/5)*y)
noncomputable def divisorSubunitSlope (y : ℝ) : ℝ :=
  -y^2/5+(1+(2/5)*(11544313/10^7))*y-11544313/10^7-(2/5)*(47881/10^5)

theorem divisorSubunitEnvelope_deriv (y : ℝ) :
    HasDerivAt divisorSubunitEnvelope
      (divisorSubunitSlope y*Real.exp (-(2/5)*y)) y := by
  have hi := hasDerivAt_id y
  have hq := (((hi.pow 2).div_const 2).sub (hi.const_mul (11544313/10^7))).add_const
    (47881/10^5)
  convert hq.mul ((hi.const_mul (-(2/5))).exp) using 1 <;>
    dsimp [divisorSubunitEnvelope,divisorSubunitQuadratic,divisorSubunitSlope] <;> ring

theorem divisorSubunitSlope_nonneg {y : ℝ}
    (hyL : 2 ≤ y) (hyU : y ≤ 622835/10^5) : 0 ≤ divisorSubunitSlope y := by
  have h := mul_nonneg (sub_nonneg.mpr hyL) (sub_nonneg.mpr hyU)
  unfold divisorSubunitSlope
  nlinarith

theorem divisorSubunitSlope_nonpos {y : ℝ}
    (hy : 622836/10^5 ≤ y) : divisorSubunitSlope y ≤ 0 := by
  have h := sq_nonneg (y-622836/10^5)
  unfold divisorSubunitSlope
  nlinarith

theorem divisorSubunitEnvelope_monotone :
    MonotoneOn divisorSubunitEnvelope (Set.Icc 2 (622835/10^5)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · intro y hy
    exact (divisorSubunitEnvelope_deriv y).continuousAt.continuousWithinAt
  · intro y hy
    exact (divisorSubunitEnvelope_deriv y).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    rw [(divisorSubunitEnvelope_deriv y).deriv]
    exact mul_nonneg (divisorSubunitSlope_nonneg hy.1.le hy.2.le) (Real.exp_pos _).le

theorem divisorSubunitEnvelope_antitone :
    AntitoneOn divisorSubunitEnvelope (Set.Ici (622836/10^5)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · intro y hy
    exact (divisorSubunitEnvelope_deriv y).continuousAt.continuousWithinAt
  · intro y hy
    exact (divisorSubunitEnvelope_deriv y).differentiableAt.differentiableWithinAt
  · intro y hy
    have hy' : 622836/10^5 ≤ y := by
      have h : 622836/10^5 < y := by simpa using hy
      exact h.le
    rw [(divisorSubunitEnvelope_deriv y).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (divisorSubunitSlope_nonpos hy') (Real.exp_pos _).le

/-- The narrow critical-point bracket is verified using rational arithmetic. -/
theorem divisorSubunitEnvelope_middle {y : ℝ}
    (hyL : 622835/10^5 ≤ y) (hyU : y ≤ 622836/10^5) :
    divisorSubunitEnvelope y ≤
      divisorSubunitQuadratic (622836/10^5)*Real.exp (-(2/5)*(622835/10^5)) := by
  have hq : divisorSubunitQuadratic y ≤ divisorSubunitQuadratic (622836/10^5) := by
    unfold divisorSubunitQuadratic
    nlinarith [mul_nonneg (sub_nonneg.mpr hyU) (by linarith : 0 ≤ y)]
  have he : Real.exp (-(2/5)*y) ≤ Real.exp (-(2/5)*(622835/10^5)) :=
    Real.exp_le_exp.mpr (by linarith)
  exact mul_le_mul hq he (Real.exp_pos _).le
    (by norm_num [divisorSubunitQuadratic])

theorem divisorSubunitEnvelope_small {y : ℝ} (hy : 0 ≤ y) (hyU : y ≤ 2) :
    divisorSubunitEnvelope y ≤ 49/100 := by
  have hq : divisorSubunitQuadratic y ≤ 49/100 := by
    unfold divisorSubunitQuadratic
    nlinarith [mul_nonneg hy (sub_nonneg.mpr hyU)]
  have he : Real.exp (-(2/5)*y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  apply (mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le).trans
  nlinarith

/-- Pure rational log certificate bounds the exponential at the left end
of the critical bracket. -/
theorem divisorSubunit_exp_certificate :
    Real.exp (-(2/5 : ℝ)*(622835/10^5)) ≤ 82798942/10^9 := by
  have h := rational_log_certificate (x:=82798942/10^9) (q:=82798942*8/10^9)
    (lo:=-(2/5)*(622835/10^5)) (hi:= -2491339/10^6) (-3) 24
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,
      rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,
      rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  have he := Real.exp_le_exp.mpr h.1
  rw [Real.exp_log (by norm_num)] at he
  norm_num at he ⊢
  exact he

theorem divisorSubunitEnvelope_peak_bound :
    divisorSubunitQuadratic (622836/10^5)*Real.exp (-(2/5)*(622835/10^5)) ≤
      (10503/10000 : ℝ) := by
  apply (mul_le_mul_of_nonneg_left divisorSubunit_exp_certificate
    (by norm_num [divisorSubunitQuadratic])).trans
  norm_num [divisorSubunitQuadratic]

/-- Global bound, including the unbounded y-tail after the critical point. -/
theorem divisorSubunitEnvelope_bound {y : ℝ} (hy : 0 ≤ y) :
    divisorSubunitEnvelope y ≤ (10503/10000 : ℝ) := by
  by_cases h2 : y ≤ 2
  · exact (divisorSubunitEnvelope_small hy h2).trans (by norm_num)
  by_cases hL : y ≤ 622835/10^5
  · apply (divisorSubunitEnvelope_monotone ⟨by linarith,hL⟩
      ⟨by norm_num,le_rfl⟩ hL).trans
    exact (divisorSubunitEnvelope_middle le_rfl (by norm_num)).trans
      divisorSubunitEnvelope_peak_bound
  by_cases hU : y ≤ 622836/10^5
  · exact (divisorSubunitEnvelope_middle (by linarith) hU).trans
      divisorSubunitEnvelope_peak_bound
  · have ha : divisorSubunitEnvelope y ≤ divisorSubunitEnvelope (622836/10^5) :=
      divisorSubunitEnvelope_antitone
        (show (622836/10^5 : ℝ) ∈ Set.Ici (622836/10^5) by norm_num)
        (show y ∈ Set.Ici (622836/10^5) by exact (lt_of_not_ge hU).le)
        (lt_of_not_ge hU).le
    apply ha.trans
    exact (divisorSubunitEnvelope_middle (by norm_num) le_rfl).trans
      divisorSubunitEnvelope_peak_bound

end TwinBrunSieve
