import TwinJacobsthal.Pass116Mass

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass116
open Goldbach.ArithmeticSupports
noncomputable section

/-- The inclusive integer estimate removes the ceiling-rounding loss. -/
theorem mass_real_sharp {z : ℝ} (hz : 19 ≤ z) :
    (∑ p ∈ roughPrimes ⌈z⌉₊, (2/(p:ℝ))*(Real.log p/Real.log z)) ≤ 2 := by
  let n := ⌈z⌉₊-1
  have hceil : 19 ≤ ⌈z⌉₊ := by exact_mod_cast hz.trans (Nat.le_ceil z)
  have hn : 16 ≤ n := by dsimp [n]; omega
  have he : n+1 = ⌈z⌉₊ := by dsimp [n]; omega
  have hnz : (n:ℝ) < z := Nat.lt_ceil.mp (by omega : n < ⌈z⌉₊)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl := Real.log_le_log hn0 hnz.le
  have hsum := inclusive_log_sum hn
  rw [he] at hsum
  have heq : (∑ p ∈ roughPrimes ⌈z⌉₊, (2/(p:ℝ))*(Real.log p/Real.log z)) =
      (2*∑ p ∈ roughPrimes ⌈z⌉₊, Real.log (p:ℝ)/p)/Real.log z := by
    rw [Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [heq]
  apply (div_le_iff₀ (Real.log_pos (show 1 < z by linarith))).mpr
  linarith only [hsum,hl]

end
end TwinJacobsthal.Pass116
