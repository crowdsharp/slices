/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.EuclideanVariationalProjectionNonexpansiveBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : EuclideanVariationalProjectionNonexpansiveBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/eu/euclidean-variational-projection-nonexpansive/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Convex Euclidean Projection Non-Expansiveness Factor (‖Π(z₁) − Π(z₂)‖₂² ≤ C · ‖z₁ − z₂‖₂²) (`euclidean-variational-projection-nonexpansive`):
    Exact sharp Lipschitz squared constant C = 1 for convex variational projection in ℝ^d. -/
def EuclideanVariationalProjectionNonexpansiveBound (C : ℝ) : Prop :=
  ∀ (d : ℕ) (z1 z2 y1 y2 : Fin d → ℝ),
    (∑ j : Fin d, (y1 j - z1 j) * (y1 j - y2 j) ≤ 0) →
    (∑ j : Fin d, (y2 j - z2 j) * (y2 j - y1 j) ≤ 0) →
    (∑ j : Fin d, (y1 j - y2 j) ^ 2) ≤ C * (∑ j : Fin d, (z1 j - z2 j) ^ 2)

theorem target_bound : EuclideanVariationalProjectionNonexpansiveBound 1 := by
  intro d z₁ z₂ y₁ y₂ h₁ h₂
  have he : (∑ j : Fin d, (y₁ j-z₁ j)*(y₁ j-y₂ j)) +
      (∑ j : Fin d, (y₂ j-z₂ j)*(y₂ j-y₁ j)) =
        (∑ j : Fin d, (y₁ j-y₂ j)^2) - (∑ j : Fin d, (y₁ j-y₂ j)*(z₁ j-z₂ j)) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hu : 2*(∑ j : Fin d, (y₁ j-y₂ j)*(z₁ j-z₂ j)) ≤
      (∑ j : Fin d, (y₁ j-y₂ j)^2) + (∑ j : Fin d, (z₁ j-z₂ j)^2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    nlinarith only [sq_nonneg ((y₁ j-y₂ j) - (z₁ j-z₂ j))]
  simp only [one_mul]
  linarith only [h₁, h₂, he, hu]

theorem coefficient_floor (C : ℝ) (h : EuclideanVariationalProjectionNonexpansiveBound C) : 1 ≤ C := by
  have hh := h 1 (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0) (by norm_num) (by norm_num)
  simpa using hh

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
