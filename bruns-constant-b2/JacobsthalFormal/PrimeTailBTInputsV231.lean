import JacobsthalFormal.PrimeTailNearBoundV230

/-! Exact interval-count inputs for the prime-tail transfer. These propositions
match the recorded Lean 4.19 BT statements, but have no proof constant here.
The twin-shift input requires a >= 5; the 2.42 input requires y > 50. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace JacobsthalFormal
open Filter Set MeasureTheory intervalIntegral
open scoped BigOperators Topology
noncomputable section

def PrimeCountingLargeBT : Prop :=
  ∀ a y : ℝ, 0 ≤ a → 50 < y →
    primeCountingReal (a+y)-primeCountingReal a < 2*y/(Real.log y+121/50)

theorem primeCountingLargeBT_iff_nat : PrimeCountingLargeBT ↔
    ∀ a y : ℝ, 0 ≤ a → 50 < y →
      ((Nat.primeCounting ⌊a+y⌋₊-Nat.primeCounting ⌊a⌋₊ : ℕ) : ℝ) <
        2*y/(Real.log y+121/50) := by
  constructor <;> intro h a y ha hy
  · rw [← primeCountingReal_interval_eq_nat a y (by linarith)]
    exact h a y ha hy
  · rw [primeCountingReal_interval_eq_nat a y (by linarith)]
    exact h a y ha hy

/-- On the far interval the 2.42 shift dominates the loss log(2). -/
theorem primeCounting_far_log_bound (hLarge : PrimeCountingLargeBT)
    {M t : ℝ} (hM : 55 ≤ M) (ht : 2*M ≤ t) :
    primeCountingReal t-primeCountingReal M < 2*(t-M)/Real.log t := by
  have hy50 : 50 < t-M := by linarith
  have ht1 : 1<t := by linarith
  have hl : 0<Real.log t := Real.log_pos ht1
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
  have hlog := Real.log_le_log (show 0<t/2 by linarith)
    (show t/2 ≤ t-M by linarith)
  rw [Real.log_div (by linarith : t ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)] at hlog
  have hd : Real.log t ≤ Real.log (t-M)+121/50 := by linarith
  have hc := hLarge M (t-M) (by linarith) hy50
  rw [show M+(t-M)=t by ring] at hc
  exact hc.trans_le (div_le_div_of_nonneg_left (by positivity) hl hd)

end
end JacobsthalFormal
