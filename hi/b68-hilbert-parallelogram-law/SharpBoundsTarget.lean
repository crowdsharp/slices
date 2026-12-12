import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under hi/b68-hilbert-parallelogram-law/ (exclude .lake/) -/


namespace SharpBounds

/-- Hilbert space parallelogram law on `Fin n → ℝ` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (x y : Fin n → ℝ),
    C * ((∑ i : Fin n, (x i) ^ 2) + (∑ i : Fin n, (y i) ^ 2)) ≤
      (∑ i : Fin n, (x i + y i) ^ 2) + (∑ i : Fin n, (x i - y i) ^ 2)

theorem target_bound : target_pred (2) := by
  intro n x y
  apply le_of_eq
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
