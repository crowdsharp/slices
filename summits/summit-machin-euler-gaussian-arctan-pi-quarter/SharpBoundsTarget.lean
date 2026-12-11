/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-machin-euler-gaussian-arctan-pi-quarter`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-machin-euler-gaussian-arctan-pi-quarter/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Specification — Euler's & Machin's Exact Arctangent Formulas for π / 4 (4 arctan(1/5) − arctan(1/239) = π / 4) (`summit-machin-euler-gaussian-arctan-pi-quarter`):
    John Machin (1706) computed 100 digits of π by discovering (5 + i)⁴ (239 − i) = 114,244 (1 + i) in ℤ[i], whose complex argument gives 4 arctan(1/5) − arctan(1/239) = π / 4 alongside Euler's (2 + i)(3 + i) = 5(1 + i) giving arctan(1/2) + arctan(1/3) = π / 4!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-machin-euler-gaussian-arctan-pi-quarter/`. -/
def target_conjecture : Prop :=
  (Real.arctan (1 / 2) + Real.arctan (1 / 3) = Real.pi / 4) ∧
  (4 * Real.arctan (1 / 5) - Real.arctan (1 / 239) = Real.pi / 4)

theorem target_theorem : target_conjecture := by
  constructor
  · simpa only [one_div] using Real.arctan_inv_2_add_arctan_inv_3
  · simpa only [one_div] using Real.four_mul_arctan_inv_5_sub_arctan_inv_239

end SharpBounds

#print axioms SharpBounds.target_theorem
