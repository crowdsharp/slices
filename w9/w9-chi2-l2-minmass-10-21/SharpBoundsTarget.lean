import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w9/w9-chi2-l2-minmass-10-21/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-chi2-l2-minmass-10-21` — Information Theory · Pearson χ² Bounds):
    Pearson χ²-to-ℓ² Divergence Envelope Under Reference Mass Floor q_min = 10/21.
    Exact Pearson χ²-to-squared-ℓ² multiplier when every reference coordinate satisfies q_i ≥ 10/21: sharp factor 1/α = 21/10. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, ((10 : ℝ) / (21 : ℝ)) ≤ q i) →
    (∑ i : Fin n, (p i - q i) ^ 2 / q i) ≤ C * (∑ i : Fin n, (p i - q i) ^ 2)

theorem target_bound : target_pred (21/10) := by
  refine ⟨by norm_num, ?_⟩
  intro n p q h
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hpos : 0 < q i := lt_of_lt_of_le (by norm_num) (h i)
  apply (div_le_iff₀ hpos).2
  nlinarith only [mul_le_mul_of_nonneg_right (h i) (sq_nonneg (p i-q i))]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
