import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ba/b66-babai-rounding-error/ (exclude .lake/) -/


namespace SharpBounds

/-- Babai nearest-integer rounding bound: `∀ x : ℝ, ∃ k : ℤ, |x - k| ≤ C` (`C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, ∃ k : ℤ, |x - (k : ℝ)| ≤ C

theorem target_bound : target_pred (1/2) := by
  intro x
  exact ⟨round x, abs_sub_round x⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
