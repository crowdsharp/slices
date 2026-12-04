import JacobsthalFormal.PrimeThirtyTailV215
import JacobsthalFormal.PrimePowerSeparationV216
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- A more precise rational lower bound for the existing factorial constant. -/
theorem primeThirtyConstant_lower_921 : (921/1000:ℝ)≤primeThirtyConstant := by
  unfold primeThirtyConstant
  rw [primeThirty_log30]
  have h2 := primePowerUpperLog2_bounds
  have h3 := primePowerUpperLog3_bounds
  have h5 := primePowerUpperLog5_bounds
  linarith

/-- Exact higher-prime-power separation for the existing Chebyshev functions. -/
theorem primePsiNat_sub_theta_exact (n : ℕ) :
    primePsiNat n-primeThetaNat n =
      ∑ p ∈ (Finset.range (Nat.sqrt n+1)).filter Nat.Prime,
        ((Nat.log p n-1:ℕ):ℝ)*Real.log (p:ℝ) :=
  PrimePowerSeparation.psi_sub_theta n

/-- A fully elementary prime-power correction with six-wheel counting. -/
theorem primePsiNat_sub_theta_sqrt {n : ℕ} (hn : 1≤n) :
    primePsiNat n-primeThetaNat n≤(Real.sqrt (n:ℝ)/3+3)*Real.log (n:ℝ) :=
  PrimePowerSeparation.psi_sub_theta_le_sqrt hn

/-- Retain the factorial constant and the complete variable correction. -/
theorem primeThetaNat_thirty_lower_explicit {n : ℕ} (hn : 30≤n) :
    primeThirtyConstant*n-1-(Real.sqrt (n:ℝ)/3+8)*Real.log (n:ℝ)≤primeThetaNat n := by
  have hpsi := primePsiNat_thirty_lower hn
  have hsep := primePsiNat_sub_theta_sqrt (by omega : 1≤n)
  nlinarith

theorem prime_log_horizon_ge_two : (2:ℝ)≤Real.log 36288 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<36) (by norm_num : (36:ℝ)≤36288)
  have he : Real.log (36:ℝ)=2*Real.log 6 := by
    rw [show (36:ℝ)=6^2 by norm_num,Real.log_pow]
    norm_num
  rw [he] at h
  have h6 := primeThirty_log6_lower
  linarith

/-- The square-root term is bounded at the first unproved kernel endpoint. -/
theorem prime_log_div_sqrt_horizon {x : ℝ} (hx : 36288≤x) :
    Real.log x/Real.sqrt x≤(21/380:ℝ) := by
  have ha : Real.exp 2≤(36288:ℝ) :=
    (Real.le_log_iff_exp_le (by norm_num)).mp prime_log_horizon_ge_two
  have h := Real.log_div_sqrt_antitoneOn ha (ha.trans hx) hx
  have hs : (190:ℝ)≤Real.sqrt (36288:ℝ) := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr
    norm_num
  have h0 : (0:ℝ)<Real.sqrt (36288:ℝ) := by positivity
  apply h.trans
  apply (div_le_iff₀ h0).mpr
  have hL := primePowerUpper_log36288
  nlinarith

/-- A two-sided Chebyshev estimate on the entire infinite tail, independent of the PNT. -/
theorem primeThetaNat_thirty_lower {n : ℕ} (hn : 36288≤n) :
    (9/10:ℝ)*n≤primeThetaNat n := by
  have hnR : (36288:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have hs0 : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hn0
  have hlog := prime_log_div_sqrt_horizon hnR
  have hL := (div_le_iff₀ hs0).mp hlog
  have hprod := mul_le_mul_of_nonneg_right hL hs0.le
  have hsquare := Real.sq_sqrt hn0.le
  have he := prime_weighted_endpoint_antitone (by norm_num : (1:ℝ)≤36288) hnR
  have hL0 : 0≤Real.log (n:ℝ) := Real.log_nonneg (by linarith)
  have hlogH := primePowerUpper_log36288
  have he' : (Real.log (n:ℝ)+1)/(n:ℝ)≤(23/2:ℝ)/36288 :=
    he.trans (div_le_div_of_nonneg_right (by linarith) (by norm_num))
  have he'' := (div_le_iff₀ hn0).mp he'
  have hlower := primeThetaNat_thirty_lower_explicit (by omega : 30≤n)
  have hc := mul_le_mul_of_nonneg_right primeThirtyConstant_lower_921 hn0.le
  nlinarith

/-- Natural-input sandwich with explicit constants. -/
theorem primeThetaNat_thirty_sandwich {n : ℕ} (hn : 36288≤n) :
    (9/10:ℝ)*n≤primeThetaNat n ∧ primeThetaNat n≤(557/500:ℝ)*n :=
  ⟨primeThetaNat_thirty_lower hn,primeThetaNat_thirty_tail hn⟩

end
end JacobsthalFormal
