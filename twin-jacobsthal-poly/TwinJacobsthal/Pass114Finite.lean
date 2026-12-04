import TwinJacobsthal.Pass114Count
import TwinJacobsthal.Pass112Power

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass114
open Goldbach.ArithmeticSupports Pass112 Pass113
noncomputable section

/-- Quantitative density already holds at every z >= 19 once the displayed
finite length budget is met; no exponential cutoff is needed here. -/
theorem survivor_lower_half {z k : ℝ} (hz : 19 ≤ z)
    (hk : 3 ≤ k) (hd : 812/25 < cubicDenominator k) (B : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (B p).card ≤ 2)
    (L : ℕ) (hL : 2*powerBudget z k ≤ (L:ℝ)) :
    (L:ℝ)*sieveV z*(mainCoefficient k/2) ≤ (survivorCount z B L:ℝ) := by
  have hcoef := mainCoefficient_pos hd
  have hm := mul_le_mul_of_nonneg_right hL hcoef.le
  have he : 2*powerBudget z k*mainCoefficient k = 2*z^(2*k+1)*(Real.log z)^4 := by
    unfold powerBudget
    field_simp [hcoef.ne']
    ring
  rw [he] at hm
  have hn := normalized_envelope hz (show 0 ≤ k by linarith)
  have hr : remainderEnvelope z k/sieveV z ≤ (L:ℝ)*mainCoefficient k/2 := by
    linarith only [hn,hm]
  have hr' := (div_le_iff₀ (sieveV_pos z)).mp hr
  have hs := survivor_lower_family hz hk (by linarith) B hc hcard L
  linarith only [hr',hs]

end
end TwinJacobsthal.Pass114
