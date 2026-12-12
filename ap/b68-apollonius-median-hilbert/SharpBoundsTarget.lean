import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ap/b68-apollonius-median-hilbert/ (exclude .lake/) -/


namespace SharpBounds

/-- Apollonius median identity on `Fin n → ℝ` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    C * (∑ i : Fin n, (a i + b i) ^ 2) ≤
      2 * ((∑ i : Fin n, (a i) ^ 2) + (∑ i : Fin n, (b i) ^ 2)) - (∑ i : Fin n, (a i - b i) ^ 2)

theorem target_bound : target_pred (1) := by
  intro n a b
  apply le_of_eq
  simp only [one_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
