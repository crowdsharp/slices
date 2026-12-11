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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/er/b41-erdos-moser-min-int-gap-m4-to-20/ (exclude .lake/) -/


namespace SharpBounds

/-- Minimum Nonzero Erdős–Moser Power-Sum Defect min_{4≤m≤20, 1≤k≤10} |∑_{j=1}^{m−1} j^k − m^k| ≥ C (`min_{4 <= m <= 20, 1 <= k <= 10} |(sum_{j=1..m-1} j^k) - m^k| >= C  (1 -> sharp 2)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ m ∈ Finset.Icc 4 20, ∀ k ∈ Finset.Icc 1 10, C ≤ |((((Finset.Icc 1 (m - 1)).sum (fun j => j ^ k) : ℕ) : ℝ) - ((m ^ k : ℕ) : ℝ))|

private def defect (m k : ℕ) : ℤ :=
  (((Finset.Icc 1 (m-1)).sum (fun j : ℕ => j^k) : ℕ) : ℤ) - ((m^k : ℕ) : ℤ)
private theorem finite_cert : ∀ m : Fin 21, ∀ k : Fin 11,
      4 ≤ m.val → 1 ≤ k.val → 2 ≤ (defect m.val k.val).natAbs := by
  decide +kernel

theorem target_bound : target_pred (2) := by
  intro m hm k hk
  obtain ⟨hm₀,hm₁⟩ := Finset.mem_Icc.mp hm
  obtain ⟨hk₀,hk₁⟩ := Finset.mem_Icc.mp hk
  have hg := finite_cert ⟨m, by omega⟩ ⟨k, by omega⟩ hm₀ hk₀
  have hr : (2 : ℝ) ≤ ((defect m k).natAbs : ℝ) := by exact_mod_cast hg
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs] at hr
  simpa only [defect, Int.cast_sub, Int.cast_natCast] using hr

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
