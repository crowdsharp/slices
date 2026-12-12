import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under vo/b68-von-neumann-trace-2d/ (exclude .lake/) -/


namespace SharpBounds

/-- 2D rearrangement / von Neumann diagonal trace inequality (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a1 a2 b1 b2 : ℝ, 0 ≤ a1 → 0 ≤ a2 → 0 ≤ b1 → 0 ≤ b2 →
    a1 * b1 + a2 * b2 ≤ C * (max a1 a2 * max b1 b2 + min a1 a2 * min b1 b2)

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro a₁ a₂ b₁ b₂ _ _ _ _
  rw [one_mul]
  rcases le_total a₁ a₂ with ha | ha <;> rcases le_total b₁ b₂ with hb | hb
  · simp only [max_eq_right ha, min_eq_left ha, max_eq_right hb, min_eq_left hb]
    linarith
  · simp only [max_eq_right ha, min_eq_left ha, max_eq_left hb, min_eq_right hb]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  · simp only [max_eq_left ha, min_eq_right ha, max_eq_right hb, min_eq_left hb]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  · simp only [max_eq_left ha, min_eq_right ha, max_eq_left hb, min_eq_right hb, le_refl]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
