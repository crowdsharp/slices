import Mathlib.Analysis.Complex.Norm

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under co/b71-complex-norm-sq-conj/ (exclude .lake/) -/


namespace SharpBounds

/-- Complex conjugate norm-squared identity `‖z * starRingEnd ℂ z - (‖z‖ ^ 2 : ℂ)‖ ≤ C` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ z : ℂ, ‖z * starRingEnd ℂ z - ((‖z‖ ^ 2 : ℝ) : ℂ)‖ ≤ C

theorem target_bound : target_pred (0) := by
  intro z
  have h : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_comm]
  rw [h, sub_self, norm_zero]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
