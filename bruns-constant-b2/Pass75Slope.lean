import TwinBrunSieve.KernelPolynomialIntegrals
import TwinBrunSieve.LinearKernel

namespace TwinBrunSieve.Certificate75
open MeasureTheory
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable def slopeCoeff (k : ℕ) : ℝ :=
  (100/111)*((k:ℝ)+1)*(-(89/222:ℝ))^k

private theorem series_identity (n : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (n+1), ((k:ℝ)+1)*x^k)*(1-x)^2 =
    1-((n:ℝ)+2)*x^(n+1)+((n:ℝ)+1)*x^(n+2) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ,add_mul,ih]
    push_cast
    simp only [pow_succ]
    ring

theorem slope_poly_upper {v : ℝ} (hv : 0 ≤ v) :
    (100/111)/(1+89/222*v)^2 ≤ kernelPoly slopeCoeff 16 v := by
  let t : ℝ := 89/222*v
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hid : kernelPoly slopeCoeff 16 v = (100/111)*
      ∑ k ∈ Finset.range (16+1), ((k:ℝ)+1)*(-t)^k := by
    unfold kernelPoly
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [slopeCoeff,t]
    rw [← neg_mul, mul_pow]
    ring
  apply (div_le_iff₀ (sq_pos_of_pos (by linarith : (0:ℝ)<1+t))).2
  change 100/111 ≤ kernelPoly slopeCoeff 16 v*(1+t)^2
  rw [hid,mul_assoc,show 1+t=1-(-t) by ring,series_identity]
  norm_num [neg_pow]
  nlinarith only [pow_nonneg ht 17,pow_nonneg ht 18]

end TwinBrunSieve.Certificate75
