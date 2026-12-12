/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/va/b41-vacca-binary-gamma-prefix-n63/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Vacca's Binary Rational Series Prefix ∑_{n=1}^{63} (−1)^n ⌊log₂ n⌋ / n ≥ C for γ (`sum_{n=1..63} (-1)^n * floor(log_2(n)) / n >= C  (1/2 = 0.50 -> sharp 0.52214165...)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 1 63).sum (fun n => ((-1 : ℝ) ^ n) * ((Nat.log 2 n : ℕ) : ℝ) / (n : ℝ))))

theorem target_bound : target_pred (5415006898610558271900391/10370762141252826907994400) := by
  unfold target_pred
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ]


#print axioms target_bound

end SharpBounds
