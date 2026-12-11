/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pt/ptolemy-diagonal-to-sides-sharp-factor/ (exclude .lake/) -/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Sharp Ptolemy Diagonal-Product Factor (|AC|·|BD| ≤ C · (|AB|·|CD| + |BC|·|DA|), Exact C = 1) (`ptolemy-diagonal-to-sides-sharp-factor`):
    Sharp universal factor 1 in Ptolemy's planar quadrilateral inequality. -/
def target_prop (C : ℝ) : Prop :=
  ∀ z1 z2 z3 z4 : ℂ,
    ‖z1 - z3‖ * ‖z2 - z4‖ ≤ C * (‖z1 - z2‖ * ‖z3 - z4‖ + ‖z2 - z3‖ * ‖z1 - z4‖)

theorem target_bound : target_prop 1 := by
  intro a b c d
  have he : (a-c)*(b-d) = (a-b)*(c-d)+(b-c)*(a-d) := by ring
  have h := norm_add_le ((a-b)*(c-d)) ((b-c)*(a-d))
  rw [← he] at h
  simpa only [norm_mul, one_mul] using h

end SharpBounds

#print axioms SharpBounds.target_bound
