import Mathlib.Analysis.Complex.Norm

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under co/b71-complex-im-le-norm/ (exclude .lake/) -/


namespace SharpBounds

/-- Imaginary part bounded by modulus: `|z.im| ≤ C * ‖z‖` for all `z : ℂ` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ z : ℂ, |z.im| ≤ C * ‖z‖

theorem target_bound : target_pred (1) := by
  refine ⟨zero_lt_one, fun z => ?_⟩
  simpa only [one_mul] using Complex.abs_im_le_norm z

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
