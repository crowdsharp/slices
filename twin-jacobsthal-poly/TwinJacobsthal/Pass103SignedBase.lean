import TwinJacobsthal.Pass103Polynomial
import TwinJacobsthal.Pass103Boundary
import TwinJacobsthal.Pass103Enclosure
import TwinJacobsthal.Pass103VUpper

namespace TwinJacobsthal.Pass103
noncomputable section

/-- A direct comparison between the arithmetic signed four-layer sum and
the exact continuous model, including the prime endpoint at X=1. -/
theorem signed_base_comparison {q : ℕ} (hq : Real.exp 6000≤(q:ℝ)) {X : ℝ}
    (hx : 0≤X) (h1 : X≤1) :
    -(85/1000000:ℝ) ≤ Pass101.signedFour q ((q:ℝ)^X)-model coefficient X ∧
    Pass101.signedFour q ((q:ℝ)^X)-model coefficient X ≤ 356/1000000 := by
  let L := Real.log q
  let V := sieveV q
  let W := (q:ℝ)^X
  have Hq : (19:ℝ)≤q := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hp : 0<(q:ℝ) := by linarith
  have hL : 6000≤L := (Real.le_log_iff_exp_le hp).mpr hq
  have hL0 : 0≤L := by linarith
  have hV : 0≤V := (sieveV_pos _).le
  have A : 2496562/1000000≤V*L^2 := (v_large_6000 hq).2
  have B : V*L^2≤24981/10000 := (v_upper_6000 hq).1
  have lV : V*L≤(24981/10000)/6000 := by
    linarith only [B, mul_le_mul_of_nonneg_left hL (mul_nonneg hV hL0)]
  have uV : V≤(24981/10000)/6000^2 := by
    linarith only [lV,mul_le_mul_of_nonneg_left hL hV]
  have W1 : 1≤W := Real.one_le_rpow (by linarith) hx
  have Wq : W≤q := by simpa [W] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ)≤q) h1
  have hs := signed_base_cutoff (by exact_mod_cast Hq : 19≤q) (by linarith : 0≤W) Wq
  have hw := polynomial_J0 W1
  have hlog : Real.log W = X*L := Real.log_rpow hp _
  rw [hlog] at hw
  have lo := mul_le_mul_of_nonneg_left hw.1 hV
  have up := mul_le_mul_of_nonneg_left hw.2 hV
  have hS : sieveV q = V := rfl
  rw [hS] at hs
  have AA := mul_le_mul_of_nonneg_right A (sq_nonneg X)
  have BB := mul_le_mul_of_nonneg_right B (sq_nonneg X)
  have x2 : X^2≤1 := by simpa using pow_le_pow_left₀ hx h1 2
  have uc := mul_le_mul_of_nonneg_left h1 (mul_nonneg hV hL0)
  have hm : model coefficient X=coefficient*X^2 := by rw [model,state_initial _ _ h1]
  have cl := mul_le_mul_of_nonneg_right initial_coefficient.1 (sq_nonneg X)
  have cu := mul_le_mul_of_nonneg_right initial_coefficient.2 (sq_nonneg X)
  change _ ≤ coefficient*X^2 at cl
  change coefficient*X^2 ≤ _ at cu
  rw [hm]
  change _ ≤ Pass101.signedFour q W-coefficient*X^2 ∧ Pass101.signedFour q W-coefficient*X^2≤_
  constructor <;> linarith only [hs.1,hs.2,lo,up,AA,BB,uc,lV,uV,x2,cl,cu]

end
end TwinJacobsthal.Pass103
