import Mathlib.Analysis.Calculus.Deriv.MeanValue
import JacobsthalFormal.PrimeThirtyPsiBoundV215
import JacobsthalFormal.PrimePowerUpperCertificateV215
set_option autoImplicit false
namespace JacobsthalFormal
noncomputable section

def primeThirtyError (x : ℝ) : ℝ := (2*(Real.log x+1)^2+35)/x

theorem primeThirtyError_hasDeriv {x : ℝ} (hx : 0<x) :
    HasDerivAt primeThirtyError ((-2*(Real.log x)^2-33)/x^2) x := by
  have h := (((((Real.hasDerivAt_log hx.ne').add_const 1).pow 2).const_mul 2).add_const 35).div (hasDerivAt_id x) hx.ne'
  convert h using 1
  · funext y
    rfl
  · simp only [id_eq, Pi.pow_apply]
    field_simp [hx.ne'] <;> ring

theorem primeThirtyError_antitone {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    primeThirtyError b≤primeThirtyError a := by
  have hm : AntitoneOn primeThirtyError (Set.Ioi (0:ℝ)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    · intro x hx
      exact (primeThirtyError_hasDeriv hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (primeThirtyError_hasDeriv (Set.mem_of_mem_of_subset hx interior_subset)).hasDerivWithinAt
    · intro x hx
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (Real.log x)]) (sq_nonneg x)
  exact hm ha (ha.trans_le hab) hab

theorem primeThirtyError_horizon {x : ℝ} (hx : 36288≤x) :
    primeThirtyError x≤(599/72576:ℝ) := by
  apply (primeThirtyError_antitone (by norm_num : (0:ℝ)<36288) hx).trans
  have hL := primePowerUpper_log36288
  have hL0 := Real.log_nonneg (by norm_num : (1:ℝ)≤36288)
  unfold primeThirtyError
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<36288)).mpr
  nlinarith

theorem primePsiNat_thirty_tail {n : ℕ} (hn : 36288≤n) :
    primePsiNat n≤(557/500:ℝ)*n := by
  have h := primePsiNat_thirty_upper n
  have hC := primeThirtyConstant_bounds.2
  have hnR : (36288:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have hE := primeThirtyError_horizon hnR
  unfold primeThirtyError at hE
  have hE' := (div_le_iff₀ hn0).mp hE
  have hC' := mul_le_mul_of_nonneg_right hC hn0.le
  nlinarith

theorem primeThetaNat_thirty_tail {n : ℕ} (hn : 36288≤n) :
    primeThetaNat n≤(557/500:ℝ)*n :=
  (primeThetaNat_le_primePsiNat n).trans (primePsiNat_thirty_tail hn)

theorem primeThetaNat_thirty_choice (n : ℕ) :
    primeThetaNat n≤min ((n:ℝ)*Real.log 4)
      ((6/5)*primeThirtyConstant*n+2*(Real.log (n:ℝ)+1)^2+35) :=
  le_min (primeThetaNat_le n) (primeThetaNat_thirty_upper n)

end
end JacobsthalFormal
