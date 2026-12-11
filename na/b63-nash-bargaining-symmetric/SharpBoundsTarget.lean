/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/na/b63-nash-bargaining-symmetric/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Nash bargaining product optimum: `∀ S > 0, ∃ x y ≥ 0, x + y ≤ S ∧ C * S^2 ≤ x * y` (`C = 1/4`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ S : ℝ, 0 < S → ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ S ∧ C * S ^ 2 ≤ x * y

theorem target_bound : target_pred (1/4) := by
  intro S hS
  refine ⟨S/2, S/2, by positivity, by positivity, ?_, ?_⟩
  · linarith
  · nlinarith

#print axioms target_bound

end SharpBounds
