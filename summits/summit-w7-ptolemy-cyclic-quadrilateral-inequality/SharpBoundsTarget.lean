/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w7-ptolemy-cyclic-quadrilateral-inequality`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w7-ptolemy-cyclic-quadrilateral-inequality/ (exclude .lake/) -/

import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Norm

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Ptolemy's Inequality (|z₁ − z₃| |z₂ − z₄| ≤ |z₁ − z₂| |z₃ − z₄| + |z₂ − z₃| |z₄ − z₁|) (`summit-w7-ptolemy-cyclic-quadrilateral-inequality`):
    For any four points z₁, z₂, z₃, z₄ ∈ ℂ, the product of diagonals is at most the sum of products of opposite sides, with equality iff the four points are concyclic in order. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w7-ptolemy-cyclic-quadrilateral-inequality/`. -/
def target_conjecture : Prop :=
  ∀ (z1 z2 z3 z4 : ℂ),
    ‖(z1 - z3) * (z2 - z4)‖ ≤ ‖(z1 - z2) * (z3 - z4)‖ + ‖(z2 - z3) * (z1 - z4)‖

private theorem plucker_four (z1 z2 z3 z4 : ℂ) :
    (z1-z3)*(z2-z4) = (z1-z2)*(z3-z4) + (z2-z3)*(z1-z4) := by ring

private theorem ptolemy_four (z1 z2 z3 z4 : ℂ) :
    ‖(z1-z3)*(z2-z4)‖ ≤ ‖(z1-z2)*(z3-z4)‖ + ‖(z2-z3)*(z1-z4)‖ := by
  rw [plucker_four]
  exact norm_add_le _ _

theorem target_theorem : target_conjecture  := by
  exact ptolemy_four

end SharpBounds.Summits

#print axioms SharpBounds.Summits.target_theorem
