import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/er/b44-erdos-moser-k4-quartic-crossover-m8-ratio/ (exclude .lake/) -/


namespace SharpBounds

/-- Quartic Erdős–Moser Crossover Ratio (∑_{j=1}^7 j⁴) / 8⁴ ≥ C (Exact 1169 / 1024 > 1 Ruling Out All m ≥ 8) (`(sum_{j=1}^7 j^4) / 8^4 >= C  (1 -> sharp 1169/1024 = 1.1416015625)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 1 7).sum (fun j => j ^ 4) : ℕ) : ℝ) / ((8 ^ 4 : ℕ) : ℝ)

theorem target_bound : target_pred (1169/1024) := by
  have h : (Finset.Icc 1 7).sum (fun j : ℕ => j ^ 4) = 4676 := by decide +kernel
  unfold target_pred
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
