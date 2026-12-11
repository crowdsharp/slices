/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-ptolemy-planar-quadrilateral-inequality`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-ptolemy-planar-quadrilateral-inequality/ (exclude .lake/) -/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Specification — Ptolemy's Planar Quadrilateral Inequality (|z₁ − z₃|·|z₂ − z₄| ≤ |z₁ − z₂|·|z₃ − z₄| + |z₂ − z₃|·|z₁ − z₄|) (`summit-ptolemy-planar-quadrilateral-inequality`):
    Claudius Ptolemy's Almagest chord inequality holds for EVERY four points z₁, z₂, z₃, z₄ ∈ ℂ in one algebraic stroke: applying the triangle inequality to (z₁ − z₃)(z₂ − z₄) = (z₁ − z₂)(z₃ − z₄) + (z₂ − z₃)(z₁ − z₄)!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-ptolemy-planar-quadrilateral-inequality/`. -/
def target_conjecture : Prop :=
  ∀ z1 z2 z3 z4 : ℂ,
    ‖z1 - z3‖ * ‖z2 - z4‖ ≤ ‖z1 - z2‖ * ‖z3 - z4‖ + ‖z2 - z3‖ * ‖z1 - z4‖

theorem target_theorem : target_conjecture := by
  intro a b c d
  have he : (a-c)*(b-d) = (a-b)*(c-d)+(b-c)*(a-d) := by ring
  have h := norm_add_le ((a-b)*(c-d)) ((b-c)*(a-d))
  rw [← he] at h
  simpa only [norm_mul] using h

end SharpBounds

#print axioms SharpBounds.target_theorem
