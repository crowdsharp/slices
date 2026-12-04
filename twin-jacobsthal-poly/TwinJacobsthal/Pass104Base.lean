import TwinJacobsthal.Pass103Polynomial
import TwinJacobsthal.Pass103Boundary
import TwinJacobsthal.Pass103Enclosure
import TwinJacobsthal.Pass103VUpper

namespace TwinJacobsthal.Pass104
open Pass103 Goldbach.ArithmeticSupports
noncomputable section

theorem zeroth_approximation {q : ℕ} (hq : Real.exp 6000≤(q:ℝ)) {Y W : ℝ}
    (hx : 0≤Y) (h1 : Y≤2) (hW : 1≤W) (hlog : Real.log W = Y*Real.log q) :
    |sieveV q*J0Inclusive W - coefficient*Y^2| ≤ 9/10000 := by
  let L := Real.log q
  let V := sieveV q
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
  have hw := polynomial_J0 hW
  rw [hlog] at hw
  change (6311/100000)*(Y*L)^2-340 ≤ J0Inclusive W ∧
    J0Inclusive W ≤ (6312/100000)*(Y*L)^2+(65/100)*(Y*L)+341 at hw
  have lo := mul_le_mul_of_nonneg_left hw.1 hV
  have up := mul_le_mul_of_nonneg_left hw.2 hV
  have AA := mul_le_mul_of_nonneg_right A (sq_nonneg Y)
  have BB := mul_le_mul_of_nonneg_right B (sq_nonneg Y)
  have x2 : Y^2≤2^2 := pow_le_pow_left₀ hx h1 2
  have uc := mul_le_mul_of_nonneg_left h1 (mul_nonneg hV hL0)
  have cl := mul_le_mul_of_nonneg_right initial_coefficient.1 (sq_nonneg Y)
  have cu := mul_le_mul_of_nonneg_right initial_coefficient.2 (sq_nonneg Y)
  change _ ≤ coefficient*Y^2 at cl
  change coefficient*Y^2 ≤ _ at cu
  change |V*J0Inclusive W-coefficient*Y^2|≤_
  apply abs_le.mpr
  constructor <;> linarith only [lo,up,AA,BB,uc,lV,uV,x2,cl,cu]

end
end TwinJacobsthal.Pass104
