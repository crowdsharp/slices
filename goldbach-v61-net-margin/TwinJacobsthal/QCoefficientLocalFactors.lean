import TwinJacobsthal.TwinProductRounding

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

/-- The rational Euler factor of the leading Q6 coefficient. -/
def qLeadingLocalFactor (x : ℝ) : ℝ :=
  (x-1)^2*(x^2+2)/(x^3*(x-2))

theorem qLeadingLocalFactor_pos {x : ℝ} (hx : 5≤x) : 0<qLeadingLocalFactor x := by
  unfold qLeadingLocalFactor
  exact div_pos (mul_pos (sq_pos_of_pos (by linarith)) (by positivity))
    (mul_pos (pow_pos (by linarith) _) (by linarith))

theorem qLeadingLocalFactor_one_le {x : ℝ} (hx : 5≤x) : 1≤qLeadingLocalFactor x := by
  unfold qLeadingLocalFactor
  apply (one_le_div (mul_pos (pow_pos (by linarith) 3) (by linarith))).mpr
  nlinarith [sq_nonneg (x-1)]

/-- The Q factor is the reciprocal twin factor times 1+2/p^2. -/
theorem qLeadingLocalFactor_twin {x : ℝ} (hx : 5≤x) :
    qLeadingLocalFactor x=(twinLocalFactor x)⁻¹*(1+2/x^2) := by
  have hx0 : x≠0 := by linarith
  have hx1 : x-1≠0 := by linarith
  have hx2 : x-2≠0 := by linarith
  rw [qLeadingLocalFactor, twinLocalFactor_eq_ratio (by linarith)]
  field_simp
  ring

/-- A rational tail majorant that telescopes after multiplying over consecutive integers. -/
theorem qLeadingLocalFactor_le_twin_inverse_cube {x : ℝ} (hx : 5≤x) :
    qLeadingLocalFactor x≤((twinLocalFactor x)⁻¹)^3 := by
  have hx0 : 0<x := by linarith
  have hx2 : 0<x-2 := by linarith
  have hb : 0<x*(x-2) := mul_pos hx0 hx2
  have hi : (twinLocalFactor x)⁻¹=1+1/(x*(x-2)) := by
    rw [twinLocalFactor_eq_ratio (by linarith)]
    field_simp
    ring
  have hfrac : 2/x^2≤2/(x*(x-2)) := by
    apply div_le_div_of_nonneg_left (by norm_num) hb
    nlinarith
  rw [show 2/(x*(x-2))=2*(1/(x*(x-2))) by ring] at hfrac
  have hs : 1+2/x^2≤(1+1/(x*(x-2)))^2 := by
    nlinarith [sq_nonneg (1/(x*(x-2)))]
  rw [qLeadingLocalFactor_twin hx, hi]
  have hn : 0≤1+1/(x*(x-2)) := by positivity
  calc
    _ ≤ (1+1/(x*(x-2)))*(1+1/(x*(x-2)))^2 := mul_le_mul_of_nonneg_left hs hn
    _ = _ := by ring

end
end TwinJacobsthal
