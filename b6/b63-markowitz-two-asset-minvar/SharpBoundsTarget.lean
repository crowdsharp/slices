/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b63-markowitz-two-asset-minvar/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Markowitz 2-asset minimum variance: `∃ w ∈ [0, 1], w^2 * v1 + (1 - w)^2 * v2 ≤ C * (v1 * v2 / (v1 + v2))` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ v1 v2 : ℝ, 0 < v1 → 0 < v2 →
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ w ^ 2 * v1 + (1 - w) ^ 2 * v2 ≤ C * (v1 * v2 / (v1 + v2))

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro v1 v2 h1 h2
  have hsum : 0 < v1 + v2 := add_pos h1 h2
  refine ⟨v2 / (v1+v2), div_nonneg h2.le hsum.le, ?_, ?_⟩
  · exact (div_le_one hsum).2 (le_add_of_nonneg_left h1.le)
  · have h : 1 - v2 / (v1 + v2) = v1 / (v1 + v2) := by field_simp; ring
    rw [h,one_mul]
    apply le_of_eq
    field_simp
    ring

#print axioms target_bound

end SharpBounds
