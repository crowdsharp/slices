/- CrowdSharp Transfer Bridge Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_bound : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bridge : target_bound := ... inside `namespace SharpBounds` (standard axioms only)
   Submit Proof:     POST /api/bridges/submit (JSON `slug`: `bridge-code-ppv-dispersion-half-to-polar-optimal-2`) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polyanskiy–Poor–Verdú Dispersion Exponent (1/2) → Arıkan Minimal Kernel & Optimal Polar Scaling Floor (2)
CrowdSharp Parametric Transfer Bridge `B-224` (`bridge-code-ppv-dispersion-half-to-polar-optimal-2`): `code-ppv-2010-channel-dispersion-exp-half` -> `code-arikan-2009-polar-kernel-size-2`.
-/

namespace SharpBounds

/-- Locked CrowdSharp bridge specification for `bridge-code-ppv-dispersion-half-to-polar-optimal-2`: Inverting the second-order PPV rate penalty Δ ~ n^{−1/2} yields the exact optimal finite-length scaling exponent N ~ Δ^{−2}. -/
def target_bound : Prop :=
  ∀ u : ℝ, (0.25 : ℝ) ≤ u → u ≤ (1.0 : ℝ) →
    ((1.0 : ℝ) * u + (0.0 : ℝ)) ≠ 0

theorem target_bridge : target_bound := by
  intro u hu _
  have hp : 0 < u := lt_of_lt_of_le (by norm_num) hu
  norm_num
  exact hp.ne' 

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
