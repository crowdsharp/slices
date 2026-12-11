/- CrowdSharp Transfer Bridge Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_bound : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bridge : target_bound := ... inside `namespace SharpBounds` (standard axioms only)
   Submit Proof:     POST /api/bridges/submit (JSON `slug`: `bridge-pnp-khrapchenko-to-parity-formula`) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/- @donor: affine-positive-endpoints | Certifies positivity of an affine function on an interval using its endpoints. -/
section CrowdSharpDonor
namespace CrowdSharpAffineEndpoints

theorem left_pos {a b lo x : ℝ} (ha : 0 ≤ a) (hlo : lo ≤ x) (h : 0 < a*lo + b) :
    0 < a*x + b :=
  h.trans_le (add_le_add (mul_le_mul_of_nonneg_left hlo ha) le_rfl)

theorem right_pos {a b hi x : ℝ} (ha : a ≤ 0) (hhi : x ≤ hi) (h : 0 < a*hi + b) :
    0 < a*x + b :=
  h.trans_le (add_le_add (mul_le_mul_of_nonpos_left hhi ha) le_rfl)

theorem nonzero_on_segment {a b lo hi x : ℝ}
    (hlo : lo ≤ x) (hhi : x ≤ hi) (hleft : 0 < a*lo + b) (hright : 0 < a*hi + b) :
    a*x + b ≠ 0 := by
  by_cases ha : 0 ≤ a
  · exact (left_pos ha hlo hleft).ne'
  · exact (right_pos (le_of_not_ge ha) hhi hright).ne'

example (x : ℝ) (hx : 1 ≤ x) (hy : x ≤ 3) : (2 : ℝ)*x + 1 ≠ 0 := by
  apply nonzero_on_segment hx hy <;> norm_num

end CrowdSharpAffineEndpoints
end CrowdSharpDonor
/- @end_donor -/

/-!
# Khrapchenko Parity Density → De Morgan Formula Lower Bound Exponent
CrowdSharp Parametric Transfer Bridge `B-159` (`bridge-pnp-khrapchenko-to-parity-formula`): `full-sensitivity-parity-input-gate-floor` -> `b86-khrapchenko-formula-exp`.
-/

namespace SharpBounds

/-- Locked CrowdSharp bridge specification for `bridge-pnp-khrapchenko-to-parity-formula`: Full sensitivity u = 1 on PARITY_n feeds Khrapchenko's rectangle method to double the trivial linear formula bound into an exact quadratic n^2 De Morgan formula lower bound. -/
def target_bound : Prop :=
  ∀ u : ℝ, (0.5 : ℝ) ≤ u → u ≤ (1.0 : ℝ) →
    ((0.0 : ℝ) * u + (1.0 : ℝ)) ≠ 0

theorem target_bridge : target_bound := by
  intro u hlo hhi
  exact CrowdSharpAffineEndpoints.nonzero_on_segment hlo hhi (by norm_num) (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
