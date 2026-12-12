import Mathlib.Analysis.Complex.Norm

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ro/b71-rouche-dominance-margin/ (exclude .lake/) -/


namespace SharpBounds

/-- Rouché's theorem non-vanishing boundary margin: `‖g‖ < ‖f‖ → C * (‖f‖ - ‖g‖) ≤ ‖f + g‖` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ f g : ℂ, ‖g‖ < ‖f‖ → C * (‖f‖ - ‖g‖) ≤ ‖f + g‖

theorem target_bound : target_pred (1) := by
  intro f g _
  rw [one_mul]
  have h := norm_add_le (f + g) (-g)
  rw [add_neg_cancel_right, norm_neg] at h
  exact sub_le_iff_le_add.mpr h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
