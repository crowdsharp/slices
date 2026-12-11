/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w7/w7-ptolemy-ratio-one/ (exclude .lake/) -/

import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Norm

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Sharp Ptolemy Diagonal-Product Ceiling Constant (AC·BD ≤ C(AB·CD + BC·DA), Exact C = 1) (`w7-ptolemy-ratio-one`):
    Exact constant C = 1, attained with equality on every cyclic quadrilateral. -/
def target_pred (C : ℝ) : Prop :=
  (1 : ℝ) ≤ C ∧ ∀ (z1 z2 z3 z4 : ℂ),
    ‖(z1 - z3) * (z2 - z4)‖ ≤ C * (‖(z1 - z2) * (z3 - z4)‖ + ‖(z2 - z3) * (z1 - z4)‖)

private theorem plucker_four (z1 z2 z3 z4 : ℂ) :
    (z1-z3)*(z2-z4) = (z1-z2)*(z3-z4) + (z2-z3)*(z1-z4) := by ring

private theorem ptolemy_four (z1 z2 z3 z4 : ℂ) :
    ‖(z1-z3)*(z2-z4)‖ ≤ ‖(z1-z2)*(z3-z4)‖ + ‖(z2-z3)*(z1-z4)‖ := by
  rw [plucker_four]
  exact norm_add_le _ _

theorem target_bound : target_pred (1) := by
  refine ⟨le_rfl, fun a b c d => ?_⟩
  simpa only [one_mul] using ptolemy_four a b c d

end SharpBounds

#print axioms SharpBounds.target_bound
