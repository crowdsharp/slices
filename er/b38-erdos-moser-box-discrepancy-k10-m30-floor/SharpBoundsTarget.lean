import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Ring.Int

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/er/b38-erdos-moser-box-discrepancy-k10-m30-floor/ (exclude .lake/) -/


namespace SharpBounds

/-- Minimum Nonzero Erdős–Moser Discrepancy min_{2≤k≤10, 2≤m≤30} |∑_{j=1}^{m−1} j^k − m^k| ≥ C (`min_{2 <= k <= 10, 2 <= m <= 30} |sum_{j=1}^{m-1} j^k - m^k| >= C  (sharp min = 2 at k = 2, m = 4: |14 - 16| = 2)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ k m : ℕ, 2 ≤ k ∧ k ≤ 10 ∧ 2 ≤ m ∧ m ≤ 30 → C ≤ |(((Finset.Icc 1 (m - 1)).sum (fun j => (j : ℝ) ^ k)) - (m : ℝ) ^ k)|

private def defect (m k : ℕ) : ℤ :=
  (((Finset.Icc 1 (m-1)).sum (fun j : ℕ => j^k) : ℕ) : ℤ) - ((m^k : ℕ) : ℤ)
private theorem finite_cert : ∀ m : Fin 31, ∀ k : Fin 11,
      2 ≤ m.val → 2 ≤ k.val → 2 ≤ (defect m.val k.val).natAbs := by
  decide +kernel

theorem target_bound : target_pred (2) := by
  intro k m ⟨hk₀,hk₁,hm₀,hm₁⟩
  have hg := finite_cert ⟨m, by omega⟩ ⟨k, by omega⟩ hm₀ hk₀
  have hr : (2 : ℝ) ≤ ((defect m k).natAbs : ℝ) := by exact_mod_cast hg
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs] at hr
  simpa only [defect, Int.cast_sub, Int.cast_sum, Int.cast_pow, Int.cast_natCast, Nat.cast_sum,
    Nat.cast_pow] using hr

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
