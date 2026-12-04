import TwinJacobsthal.RoundedRationalSum
import TwinJacobsthal.GPrimeSecondLogTail

namespace TwinJacobsthal

def gSecondLogRationalLower (n : ℕ) : ℚ :=
  if qLeadingPrimeCheck n then
    2*(max 0 (rationalLogLowerFast n (logDyadicExponentPrecise n)))^2*
      (4*(n:ℚ)^2-5*n+2)/((n:ℚ)^2*(n-1)^2) else 0

def gSecondLogRationalUpper (n : ℕ) : ℚ :=
  if qLeadingPrimeCheck n then
    2*(rationalLogUpperFast n (logDyadicExponentPrecise n))^2*
      (4*(n:ℚ)^2-5*n+2)/((n:ℚ)^2*(n-1)^2) else 0

noncomputable section

theorem gSecondLogTerm_rational_bounds (n : ℕ) :
    (gSecondLogRationalLower n:ℝ)≤gPrimeSecondLogTerm n ∧
      gPrimeSecondLogTerm n≤(gSecondLogRationalUpper n:ℝ) := by
  by_cases hp : qLeadingPrimeCheck n=true
  · have hn := (qLeadingPrimeCheck_iff n).mp hp
    have hnr : (5:ℝ)≤n := by exact_mod_cast hn.2
    have hlo := rationalLogLowerPrecise_le_log (n:=n) (m:=20) (by omega)
      (le_pow_logDyadicExponentPrecise n)
    have hhi := log_le_rationalLogUpperPrecise (n:=n) (m:=20) (by omega)
      (le_pow_logDyadicExponentPrecise n)
    have hln : 0≤Real.log (n:ℝ) := Real.log_nonneg (by linarith)
    have hl : (max 0 (rationalLogLowerFast n (logDyadicExponentPrecise n)):ℝ)≤Real.log (n:ℝ) := by
      rw [rationalLogLowerFast_eq (by omega : 0<n) (le_pow_logDyadicExponentPrecise n)]
      exact max_le hln hlo
    have hu : Real.log (n:ℝ)≤(rationalLogUpperFast n (logDyadicExponentPrecise n):ℝ) := by
      rwa [rationalLogUpperFast_eq (by omega : 0<n) (le_pow_logDyadicExponentPrecise n)]
    have hl2 := pow_le_pow_left₀ (le_max_left (0:ℝ) _) hl 2
    have hu2 := pow_le_pow_left₀ hln hu 2
    have hp0 : 0≤4*(n:ℝ)^2-5*n+2 := by nlinarith
    simp only [gSecondLogRationalLower,gSecondLogRationalUpper,hp,Bool.true_eq,
      if_true,gPrimeSecondLogTerm,if_pos hn,gPrimeSecondLogWeight,Rat.cast_div,
      Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_one,Rat.cast_natCast,
      Rat.cast_ofNat,Rat.cast_pow,Rat.cast_max,Rat.cast_zero]
    constructor <;> apply div_le_div_of_nonneg_right _ (by positivity) <;>
      apply mul_le_mul_of_nonneg_right _ hp0 <;> linarith
  · have hn : ¬(n.Prime ∧ 5≤n) := by simpa only [qLeadingPrimeCheck_iff] using hp
    simp [gSecondLogRationalLower,gSecondLogRationalUpper,hp,gPrimeSecondLogTerm,hn]

end
end TwinJacobsthal
