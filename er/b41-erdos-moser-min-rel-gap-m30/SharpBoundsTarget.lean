import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/er/b41-erdos-moser-min-rel-gap-m30/ (exclude .lake/) -/


namespace SharpBounds

/-- Closest Relative Near-Miss min_{4≤m≤30, 1≤k≤24} |m^{-k} ∑_{j=1}^{m−1} j^k − 1| ≤ C (at m = 26, k = 17) (`min_{4 <= m <= 30, 1 <= k <= 24} |(sum_{j=1..m-1} j^k) / m^k - 1| <= C  (1/100 = 0.01 -> 0.00138873...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ m ∈ Finset.Icc 4 30, ∃ k ∈ Finset.Icc 1 24, |((((Finset.Icc 1 (m - 1)).sum (fun j => j ^ k) : ℕ) : ℝ) / ((m ^ k : ℕ) : ℝ) - 1)| ≤ C

theorem target_bound : target_pred (9317033032912618879/6709037369142903701504) := by
  refine ⟨26, by decide, 17, by decide, ?_⟩
  have h : (Finset.Icc 1 25).sum (fun j : ℕ => j^17) = 1132252736802588492963625 := by decide +kernel
  norm_num [h, abs_of_nonneg, abs_of_nonpos]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
