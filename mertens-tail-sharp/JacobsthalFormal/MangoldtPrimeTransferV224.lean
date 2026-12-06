import JacobsthalFormal.MangoldtExplicitDecayV224
import JacobsthalFormal.PrimePowerSeparationV216
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Connecting the new real-endpoint Mangoldt chain to the established
prime-power separation and obtaining actual prime-only bounds and asymptotics. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter
open scoped Topology BigOperators
noncomputable section

def primeThetaSummatory (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊x⌋₊+1)).filter Nat.Prime, Real.log (p:ℝ)

theorem mangoldtSummatory_eq_primePowerPsi (x : ℝ) :
    mangoldtSummatory x = PrimePowerSeparation.psi ⌊x⌋₊ := rfl

theorem primeThetaSummatory_eq_primePowerTheta (x : ℝ) :
    primeThetaSummatory x = PrimePowerSeparation.theta ⌊x⌋₊ := rfl

theorem mangoldt_primeTheta_gap_nonneg (x : ℝ) :
    0 ≤ mangoldtSummatory x-primeThetaSummatory x := by
  rw [mangoldtSummatory_eq_primePowerPsi, primeThetaSummatory_eq_primePowerTheta,
    PrimePowerSeparation.psi_sub_theta]
  apply Finset.sum_nonneg
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).2
  exact mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (by exact_mod_cast hp'.one_lt.le))

/-- The existing six-wheel prime-power correction, now at every real endpoint. -/
theorem mangoldt_primeTheta_gap_bound {x : ℝ} (hx : 1 ≤ x) :
    mangoldtSummatory x-primeThetaSummatory x ≤ (Real.sqrt x/3+3)*Real.log x := by
  have hx0 : 0 ≤ x := by linarith
  have hn : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by simpa using hx)
  have hnR : (1:ℝ) ≤ (⌊x⌋₊:ℝ) := by exact_mod_cast hn
  have hf : (⌊x⌋₊:ℝ) ≤ x := Nat.floor_le hx0
  have hl := Real.log_le_log (by linarith : (0:ℝ) < (⌊x⌋₊:ℝ)) hf
  have hs := Real.sqrt_le_sqrt hf
  rw [mangoldtSummatory_eq_primePowerPsi, primeThetaSummatory_eq_primePowerTheta]
  exact (PrimePowerSeparation.psi_sub_theta_le_sqrt hn).trans
    (mul_le_mul (by linarith) hl (Real.log_nonneg hnR) (by positivity))

def primeThetaExplicitError (x : ℝ) : ℝ :=
  mangoldtExplicitError x+(Real.sqrt x/3+3)*Real.log x/x

/-- An explicit prime-only estimate using the proved Mangoldt error and actual prime-power correction. -/
theorem primeThetaSummatory_explicit_decay {x : ℝ} (hx : 2*Real.exp 1 ≤ x) :
    |primeThetaSummatory x/x-1| ≤ primeThetaExplicitError x := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have heq : primeThetaSummatory x/x-1 =
      (mangoldtSummatory x/x-1)-(mangoldtSummatory x-primeThetaSummatory x)/x := by ring
  rw [heq]
  calc
    _ ≤ |mangoldtSummatory x/x-1|+|(mangoldtSummatory x-primeThetaSummatory x)/x| := abs_sub _ _
    _ = |mangoldtSummatory x/x-1|+(mangoldtSummatory x-primeThetaSummatory x)/x := by
      rw [abs_of_nonneg (div_nonneg (mangoldt_primeTheta_gap_nonneg x) hx0.le)]
    _ ≤ primeThetaExplicitError x := add_le_add (mangoldtSummatory_explicit_decay hx)
      (div_le_div_of_nonneg_right (mangoldt_primeTheta_gap_bound hx1) hx0.le)

/-- The explicit normalized prime-power correction tends to zero. -/
theorem primePowerCorrection_tendsto_zero :
    Tendsto (fun x : ℝ => (Real.sqrt x/3+3)*Real.log x/x) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun x : ℝ => Real.log x/Real.sqrt x) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have hone : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  have hsum : Tendsto (fun x : ℝ => (1/3)*(Real.log x/Real.sqrt x)+3*(Real.log x/x)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hhalf.const_mul (1/3:ℝ)).add (hone.const_mul (3:ℝ))
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hs := Real.sq_sqrt hx.le
  have hr : Real.sqrt x/x = 1/Real.sqrt x := by
    apply (div_eq_div_iff (ne_of_gt hx) (ne_of_gt (Real.sqrt_pos.mpr hx))).mpr
    nlinarith only [hs]
  symm
  calc
    _ = (Real.sqrt x/x)*(Real.log x/3)+3*(Real.log x/x) := by ring
    _ = _ := by rw [hr]; ring

theorem primeThetaExplicitError_tendsto_zero : Tendsto primeThetaExplicitError atTop (𝓝 0) := by
  unfold primeThetaExplicitError
  simpa using mangoldtExplicitError_tendsto_zero.add primePowerCorrection_tendsto_zero

/-- The actual sum of log p over primes up to x has main term x. -/
theorem primeThetaSummatory_div_tendsto_one :
    Tendsto (fun x : ℝ => primeThetaSummatory x/x) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ primeThetaExplicitError_tendsto_zero
  filter_upwards [eventually_ge_atTop (2*Real.exp 1)] with x hx
  exact primeThetaSummatory_explicit_decay hx

end
end JacobsthalFormal
