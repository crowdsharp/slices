import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 5-Prime Wheel W₅ = 2310 Coprime Residue Density φ(2310) / 2310 ≤ C (Exact 16 / 77) (`|{1 <= k <= 2310 : gcd(k, 2310) = 1}| / 2310 <= C  (8/35 -> sharp 16/77)`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 1 2310).filter (fun k => Nat.gcd k 2310 = 1)).card : ℕ) : ℝ) / 2310 ≤ C

end SharpBounds

namespace SharpBounds

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem wheel_count :
    ((Finset.Icc 1 2310).filter (fun k => Nat.gcd k 2310 = 1)).card = 480 := by
  decide +kernel

theorem target_bound : target_pred (16 / 77) := by
  unfold target_pred
  rw [wheel_count]
  norm_num

end SharpBounds
#print axioms SharpBounds.target_bound
