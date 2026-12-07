import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace SharpBounds

/-- Frontier A v11 stride-traded saving c ≤ (3/50) log(W / φ(W)^(4/3)...) anchored to the 30,030-wheel 4/3 gain. -/
def target_pred (c : ℝ) : Prop :=
  0 < c ∧ ∃ (a b : ℕ), 1 ≤ a ∧ a < b ∧ b ≤ 30030 ∧
    (4 : ℝ) * (a : ℝ) ≤ 3 * (b : ℝ) ∧
    c ≤ (3 / 50 : ℝ) * Real.log ((b : ℝ) / (a : ℝ))

end SharpBounds
namespace SharpBounds

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem wheel_count :
    ((Finset.Icc 1 2310).filter (fun k => Nat.gcd k 2310 = 1)).card = 480 := by
  decide +kernel


theorem stride_log_bound :
    (17260924347106 / 1000000000000000 : ℝ) ≤ 3 / 50 * Real.log (4 / 3) := by
  have h := Real.sum_range_le_log_div (x := (1/7 : ℝ)) (by norm_num) (by norm_num) 10
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

theorem target_bound : target_pred (17260924347106 / 1000000000000000) := by
  refine ⟨by norm_num, 360, ((Finset.Icc 1 2310).filter (fun k => Nat.gcd k 2310 = 1)).card, ?_⟩
  rw [wheel_count]
  norm_num
  convert stride_log_bound using 1 <;> norm_num

end SharpBounds
#print axioms SharpBounds.target_bound
