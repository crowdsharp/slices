import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w12-skewed-chi2-triangular-floor-25-11/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-skewed-chi2-triangular-floor-25-11` — Information Theory · Joint Range of f-Divergences):
    Skewed Pearson–Neyman χ² vs. Triangular-Discrimination Dominance Constant for Weights (25², 11²).
    Exact sharp dominance multiplier (u+v)² = 1296 bounding 625·χ²(P‖Q) + 121·χ²(Q‖P) below by C·Δ(P, Q), strictly exceeding the uncoupled sum u² + v² = 746 by 2uv = 550. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < p i ∧ 0 < q i) →
    (∑ i : Fin n, p i) = 1 → (∑ i : Fin n, q i) = 1 →
    C * (∑ i : Fin n, (p i - q i) ^ 2 / (p i + q i)) ≤
      (625 : ℝ) * (∑ i : Fin n, (p i - q i) ^ 2 / q i) +
      (121 : ℝ) * (∑ i : Fin n, (p i - q i) ^ 2 / p i)

theorem target_bound : target_pred (1296) := by
  refine ⟨by norm_num, ?_⟩
  intro n p q h _ _
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hp,hq⟩ := h i
  have hs := add_pos hp hq
  have hpoint : (1296 : ℝ)/(p i+q i) ≤ (625 : ℝ)/q i + (121 : ℝ)/p i := by
    field_simp [hp, hq, hs]
    nlinarith only [sq_nonneg ((25 : ℝ)*p i - 11*q i)]
  calc
    _ = (p i-q i)^2 * ((1296 : ℝ)/(p i+q i)) := by ring
    _ ≤ (p i-q i)^2 * ((625 : ℝ)/q i + (121 : ℝ)/p i) :=
      mul_le_mul_of_nonneg_left hpoint (sq_nonneg _)
    _ = _ := by ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
