/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ra/b42-ramanujan-divisor-sq-mean-n100/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Ramanujan Divisor Second-Moment Mean (1/100) ∑_{n=1}^{100} d(n)² ≤ C (`(1/100) * sum_{n=1..100} d(n)^2 <= C  (35 -> sharp 1523/50 = 30.46)`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 1 100).sum (fun n => (((Finset.Icc 1 n).filter (fun d => d ∣ n)).card) ^ 2) : ℕ) : ℝ) ≤ C * 100

set_option maxRecDepth 4096 in
private theorem exact_sum :
    (∑ n ∈ Finset.Icc 1 100, ((Finset.Icc 1 n).filter (fun d => d ∣ n)).card^2) =
      3046 := by
  decide +kernel

theorem target_bound : target_pred (1523/50) := by
  unfold target_pred
  rw [exact_sum]
  norm_num

theorem coefficient_floor (C : ℝ) (h : target_pred C) : (1523/50:ℝ) ≤ C := by
  unfold target_pred at h
  rw [exact_sum] at h
  norm_num at h ⊢
  linarith

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
