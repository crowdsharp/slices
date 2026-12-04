import TwinJacobsthal.RationalLogUpper

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

/-- The absolute Q-kernel Euler factor, expressed using the three-quarter power t. -/
def qMassFactorAt (x t : ℝ) : ℝ :=
  1+6/((x-2)*t)+(3*x+6)/((x-2)*t^2)+(2*x+2)/((x-2)*t^3)

def qMassLocalFactor (x : ℝ) : ℝ := qMassFactorAt x (x^(3/4:ℝ))

theorem qMassFactorAt_large {x t : ℝ} (hx : 256≤x) (ht : 64≤t) (htx : 4*t≤x) :
    qMassFactorAt x t≤1+5/t^2 := by
  have hd : 0<x-2 := by linarith
  have ht0 : 0<t := by linarith
  have hdiv : (2*x+2)/t≤(2*x+2)/64 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) ht
  have hnum : 6*t+(3*x+6)+(2*x+2)/t≤5*(x-2) := by linarith
  have he : qMassFactorAt x t=1+(6*t+(3*x+6)+(2*x+2)/t)/((x-2)*t^2) := by
    unfold qMassFactorAt
    field_simp
    ring
  rw [he]
  have h := div_le_div_of_nonneg_right hnum (mul_nonneg hd.le (sq_nonneg t))
  have he2 : 5*(x-2)/((x-2)*t^2)=5/t^2 := by field_simp; ring
  rw [he2] at h
  linarith

/-- A uniform p-series majorant for all factors beyond the certificate cutoff. -/
theorem qMassLocalFactor_large {x : ℝ} (hx : 256≤x) :
    qMassLocalFactor x≤1+5*x^(-(3/2:ℝ)) := by
  have hx0 : 0<x := by linarith
  have hq : (4:ℝ)≤x^(1/4:ℝ) := by
    have he : (256:ℝ)^(1/4:ℝ)=4 := by
      rw [show (256:ℝ)=4^4 by norm_num]
      simpa using Real.pow_rpow_inv_natCast (show (0:ℝ)≤4 by norm_num) (by decide : (4:ℕ)≠0)
    calc
      (4:ℝ) = (256:ℝ)^(1/4:ℝ) := he.symm
      _ ≤ _ := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤256) hx (by norm_num)
  have ht : (64:ℝ)≤x^(3/4:ℝ) := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) hq 3
    rw [← Real.rpow_mul_natCast hx0.le] at h
    norm_num at h
    exact h
  have htx : 4*x^(3/4:ℝ)≤x := by
    have h := mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg hx0.le (3/4:ℝ))
    rw [← Real.rpow_add hx0] at h
    norm_num at h
    exact h
  have h := qMassFactorAt_large hx ht htx
  have he : (x^(3/4:ℝ))^2=x^(3/2:ℝ) := by
    rw [← Real.rpow_mul_natCast hx0.le]; norm_num
  rw [he] at h
  simpa only [qMassLocalFactor, Real.rpow_neg hx0.le, div_eq_mul_inv] using h

end
end TwinJacobsthal
